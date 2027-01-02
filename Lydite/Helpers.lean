namespace Lydite

-- Not String names: a misspelled helper would compile and fail only when the Ruby runs.
inductive Helper where
  | ctor | tag | listOf | arrayOf | rc | own | persist | some | panic | error
  | charStart | charAt | nextPos | prevPos | extract | stringSet | stringHash | mixHash | bucket | nextWhile | copySlice
  | floatStr | floatPow | floatPick | whole | domain | f32 | roundFloat | fma | sliceText | trimSlice | splitOn | splitSlices | reverseOnto | nameEq | quote | pretty
  | closure | apply | thunk | stream | ref | getLine | io | handle | metadata | once | trace | indexError | build | binary | recall | recallTable | tables | snapshot | text | heldText | bare | date | time
  deriving BEq, Repr

def scalarKey (slot offset : Nat) : Nat := slot * 8 + offset

-- Not more classes: constructors wider than this are rare, and the rest of their fields share one Array.
def ctorWidth : Nat := 4

def fieldOf (x : String) (i : Nat) : String :=
  if i < ctorWidth then s!"{x}.f{i}" else s!"{x}.extra[{i - ctorWidth}]"

def newCtor (tag : String) (args : List String) : String :=
  if args.length ≤ ctorWidth then s!"Lydite::Ctor{args.length}.new({", ".intercalate (tag :: args)})"
  else s!"Lydite::CtorN.new({", ".intercalate (tag :: args.take ctorWidth)}, [{", ".intercalate (args.drop ctorWidth)}])"

namespace Helper

-- Not literal numbers: constructor tags and scalar slots are Lean's, read from Lean here.
def errorTag (e : IO.Error) : String := toString e.ctorIdx

open Std in
def formatTag (f : Format) : String := toString f.ctorIdx

def all : List Helper :=
  [.ctor, .tag, .listOf, .arrayOf, .rc, .own, .persist, .some, .panic, .error, .charStart, .charAt, .nextPos,
   .prevPos, .extract, .stringSet, .stringHash, .mixHash, .bucket, .nextWhile, .copySlice, .floatStr, .floatPow, .floatPick, .whole, .domain, .f32, .roundFloat, .fma, .sliceText, .trimSlice, .splitOn, .splitSlices, .reverseOnto, .nameEq, .quote, .pretty,
   .closure, .apply, .thunk, .stream, .ref, .getLine, .io, .handle, .metadata, .once, .trace, .indexError, .build, .binary, .recall, .recallTable, .tables, .snapshot, .text, .heldText, .bare, .date, .time]

def deps : Helper → List Helper
  | .listOf | .rc | .date | .time => [.ctor]
  | .ref => [.persist]
  | .own => [.rc, .arrayOf, .indexError]
  | .apply => [.closure]
  | .thunk => [.apply, .once, .persist]
  | .stream => [.closure, .getLine]
  | .getLine => [.io]
  | .io | .nameEq => [.ctor]
  | .metadata => [.io]
  | .fma => [.roundFloat]
  | .trimSlice => [.ctor, .rc]
  | .pretty => [.ctor]
  | .splitOn => [.listOf]
  | .splitSlices => [.ctor, .rc, .own, .sliceText]
  | .reverseOnto => [.rc]
  | .extract => [.charStart]
  | .stringSet => [.charStart, .nextPos]
  | .nextWhile => [.nextPos, .charAt, .apply]
  | .ctor | .tag | .closure | .arrayOf | .some | .panic | .error | .charStart | .charAt | .nextPos | .prevPos | .stringHash | .mixHash | .bucket
  | .floatStr | .floatPow | .floatPick | .whole | .domain | .f32 | .roundFloat | .sliceText | .quote | .copySlice | .handle | .once | .persist | .trace | .indexError | .build | .binary | .recall | .tables | .text | .bare => []
  | .recallTable => [.recall, .tables]
  | .snapshot => [.tables]
  | .heldText => [.text]

private def ctorClass (name : String) (n : Nat) (extra : Bool) : String :=
  let fs := (List.range n).map (s!"f{·}")
  let ps := fs ++ (if extra then ["extra"] else [])
  let accessors := if fs.isEmpty then "" else s!"      attr_accessor {", ".intercalate (fs.map (":" ++ ·))}\n"
  let reader := if extra then "      attr_reader :extra\n" else ""
  let sets := ps.foldl (fun acc f => acc ++ s!"        @{f} = {f}\n") ""
  let yields := fs.foldl (fun acc f => acc ++ s!"        yield @{f}\n") "" ++
    (if extra then "        @extra.each { |f| yield f }\n" else "")
  s!"    class {name} < Ctor\n{accessors}{reader}\n      def initialize({", ".intercalate ("tag" :: ps)})\n" ++
  s!"        @tag = tag\n        @scalars = nil\n        @rc = 1\n{sets}      end\n\n" ++
  s!"      def each_field\n{yields}      end\n    end\n"

def ctorCode : String :=
  "    # Not a Data: IR may write fields of a constructor it owns.
    # Not an Array of fields: it doubled the allocations of every constructor.
    class Ctor
      attr_accessor :tag, :rc
      # Not created on read: IR writes every scalar of a constructor before reading it.
      attr_reader :scalars
      # Not decoded again: a value Lean only moved comes back as the Data it was made from.
      attr_reader :origin

      # Not an owned constructor: writing to it in place would leave `origin` out of date.
      def keep(data)
        @rc = 0
        @origin = data
        self
      end

      def adopt(data)
        keep(data) if ::Ractor.shareable?(data)
        data
      end

      def self.of(tag, fields)
        return CtorN.new(tag, *fields.first(" ++ toString ctorWidth ++ "), fields.drop(" ++ toString ctorWidth ++ ")) if fields.size > " ++ toString ctorWidth ++ "

        WIDTHS[fields.size].new(tag, *fields)
      end

      # Not really freezing: IR still writes the tag and scalars of a constructor it has shared.
      # Not a separate flag: a count of 0 means shared for good, so `isShared` reads one field.
      def freeze
        @rc = 0
        self
      end

      def frozen? = @rc.zero?

      def fields = [].tap { |a| each_field { |f| a << f } }

      def parts = fields

      def ==(other)
        other.is_a?(Ctor) && tag == other.tag && fields == other.fields && known_scalars == other.known_scalars
      end
      alias eql? ==

      def hash = [tag, fields, known_scalars].hash

      def scalars! = @scalars ||= {}

      def inspect = \"#<ctor #{tag} #{fields.inspect}#{known_scalars.empty? ? \"\" : \" #{known_scalars.inspect}\"}>\"

      EMPTY = {}.freeze
      private_constant :EMPTY

      protected

      def known_scalars = @scalars || EMPTY
    end

" ++ "\n".intercalate ((List.range (ctorWidth + 1)).map (fun n => ctorClass s!"Ctor{n}" n false) ++ [ctorClass "CtorN" ctorWidth true]) ++
  "\n    Ctor::WIDTHS = [" ++ ", ".intercalate ((List.range (ctorWidth + 1)).map (s!"Ctor{·}")) ++ "].freeze\n"

-- Not a Ruby method: it would return both halves of the product in an Array.
def mulHash (hi lo ind : String) : String :=
  s!"{ind}a = {lo} * 0xe995\n{ind}b = {lo} * 0x5bd1 + (a >> 16)\n" ++
  s!"{ind}{hi} = {hi} * 0xe995 + ({hi} * 0x5bd1 + {lo} * 0xc6a4 & 0xffff) * 0x10000 + {lo} * 0xa793 + (b >> 16) & 0xffffffff\n" ++
  s!"{ind}{lo} = (b & 0xffff) << 16 | a & 0xffff\n"

-- Not a separate runtime file: generated Ruby carries only the helpers it uses.
def code : Helper → String
  | .ctor => ctorCode
  -- Not `fetch` with a Bignum: it raises RangeError, where an index past the end of a Lean Array is an IndexError.
  | .indexError => "    def index_error(arr, i) = raise ::IndexError, \"index #{i} outside of array bounds: #{-arr.size}...#{arr.size}\"
"
  | .tag => "    def tag(x) = x.is_a?(::Integer) ? x : x.tag
"
  | .listOf => "    def list_of(arr)
      tail = 0
      arr.reverse_each { |x| tail = Ctor2.new(1, x, tail) }
      tail
    end
"
  | .arrayOf => "    def array_of(list)
      out = []
      until list.is_a?(::Integer)
        out << list.f0
        list = list.f1
      end
      out
    end
"
  -- Not counting Strings, closures or thunks: freezing them still marks them shared for good.
  -- Not a count on a frozen value: it is shared for good (a constant, or Ruby's own).
  | .rc => "    # Not a `case`: YJIT gives up in one that meets an Array first, and stops its callers too.
    # Not `inc_by(x, 1)`: the extra call made code that shares Strings 40% slower.
    def inc(x)
      if Ctor === x
        rc = x.rc
        x.rc = rc + 1 if rc != 0
      elsif ::Array === x
        x.instance_variable_set(:@rc, (x.instance_variable_get(:@rc) || 1) + 1) unless x.frozen?
      elsif !(::Integer === x || x.nil?)
        x.freeze
      end
      x
    end

    def inc_by(x, n)
      case x
      when Ctor
        rc = x.rc
        x.rc = rc + n unless rc.zero?
      when ::Array
        x.instance_variable_set(:@rc, (x.instance_variable_get(:@rc) || 1) + n) unless x.frozen?
      when ::Integer, nil
      else
        x.freeze
      end
      x
    end

    # Not recursion when a count reaches zero: freeing a long list would overflow Ruby's stack.
    def dec(x)
      case x
      when Ctor
        rc = x.rc
        return if rc.zero?
        return x.rc = rc - 1 if rc > 1

        x.rc = 0
      when ::Array then return unless drop(x)
      else return
      end
      # Not a work list up front: most freed values free nothing else, and the Array showed in profiles.
      work = nil
      while x
        # Not one block for both: a Ctor yields its fields without building an Array.
        # Not `drop` for a constructor: freeing an Array visits every element, and the call dominated.
        if Ctor === x
          x.each_field do |c|
            if Ctor === c
              rc = c.rc
              next if rc.zero?

              c.rc = rc - 1
              (work ||= []) << c if rc == 1
            elsif !(::Integer === c) && drop(c)
              (work ||= []) << c
            end
          end
        else
          x.each do |c|
            if Ctor === c
              rc = c.rc
              next if rc.zero?

              c.rc = rc - 1
              (work ||= []) << c if rc == 1
            elsif !(::Integer === c) && drop(c)
              (work ||= []) << c
            end
          end
        end
        x = work&.pop
      end
    end

    def drop(x)
      case x
      when Ctor
        rc = x.rc
        return false if rc.zero?

        x.rc = rc - 1
        rc == 1
      when ::Array
        return false if x.frozen?

        rc = (x.instance_variable_get(:@rc) || 1) - 1
        x.instance_variable_set(:@rc, rc)
        rc.zero?
      else
        false
      end
    end

    def shared?(x)
      case x
      when Ctor then x.rc != 1
      when ::Array then x.frozen? || (x.instance_variable_get(:@rc) || 1) > 1
      else x.frozen?
      end
    end

    # Not freezing a field of a constructor freed right after: the field has one owner again, so a String still grows in place.
    def take(x, from) = from.rc == 1 && !(Ctor === x || ::Array === x) ? x : inc(x)

    # Not frozen elements counted: a frozen container is shared for good, and so is what it holds.
    def owned(e, arr) = arr.frozen? ? e.freeze : inc(e)
"
  -- Not `dup`: it would copy the count with the elements.
  -- Not copying without counting the elements: both Arrays hold them until the old one is dropped.
  -- Not `own(arr).tap { ... }` for set and swap: the block costs an allocation on every write in a loop.
  | .own => "    def own(arr)
      return arr unless shared?(arr)

      out = ::Array.new(arr)
      if arr.frozen?
        out.each(&:freeze)
      else
        # Not `inc` for a constructor: a copied Array counts every element, and the call dominated heap-style loops.
        out.each { |e| Ctor === e ? ((rc = e.rc).zero? || e.rc = rc + 1) : inc(e) }
        dec(arr)
      end
      out
    end

    # Not `own(arr)` first: most Arrays have one holder, and writes in a loop pay for the call.
    def push(arr, x) = (arr.frozen? || (arr.instance_variable_get(:@rc) || 1) > 1 ? own(arr) : arr).push(x)

    def set(arr, i, v)
      arr = own(arr) if arr.frozen? || (arr.instance_variable_get(:@rc) || 1) > 1
      old = arr[i]
      arr[i] = v
      dec(old) unless ::Integer === old
      arr
    end

    def set_checked(arr, i, v)
      i <= 0x3fffffffffffffff ? arr.fetch(i) : index_error(arr, i)
      arr = own(arr) if arr.frozen? || (arr.instance_variable_get(:@rc) || 1) > 1
      old = arr[i]
      arr[i] = v
      dec(old) unless ::Integer === old
      arr
    end

    def swap(arr, i, j)
      arr = own(arr) if arr.frozen? || (arr.instance_variable_get(:@rc) || 1) > 1
      arr[i], arr[j] = arr[j], arr[i]
      arr
    end

    def move_back(arr, i, j)
      return arr unless i < j

      arr = own(arr) if arr.frozen? || (arr.instance_variable_get(:@rc) || 1) > 1
      arr.insert(i, arr.delete_at(j))
    end

    def pop(arr)
      arr = own(arr) if arr.frozen? || (arr.instance_variable_get(:@rc) || 1) > 1
      dec(arr.pop)
      arr
    end

    # Not taking the elements over: a shared list still holds them.
    def to_array(list)
      out = array_of(list)
      out.each { |e| inc(e) }
      dec(list)
      out
    end
"
  -- Not a shallow freeze: a value every thread can reach must never have a count written, or two threads lose an update.
  | .persist => "    def persist(x)
      seen = {}.compare_by_identity
      work = [x]
      until work.empty?
        o = work.pop
        next if o.nil? || ::Integer === o || seen.key?(o)

        seen[o] = true
        if ::Array === o
          work.concat(o)
        elsif o.respond_to?(:parts)
          work.concat(o.parts)
        end
        o.freeze
      end
      x
    end
"
  | .some => "    def some(o) = o.is_a?(::Integer) ? nil : o.f0
"
  | .panic => "    class Panic < ::StandardError; end
"
  -- Not the value as the message alone: a caller needs the `Except` error itself, which may be a Data.
  | .error => "    class Error < ::StandardError
      attr_reader :value

      def initialize(value)
        @value = value
        super(value.is_a?(::String) ? value : value.inspect)
      end
    end
"
  | .trace => "    # Not a SystemStackError: `rescue => e` skips it, so a caller could not recover from deep recursion.
    class StackOverflow < ::StandardError; end

    # Not rewriting `e.backtrace`: callers and tools expect Ruby's own frames there.
    def backtrace(e)
      locs = e.backtrace_locations
      # Not the locations alone: `set_backtrace` replaces the strings but keeps them.
      return e.backtrace || [] unless locs && locs.map(&:to_s) == e.backtrace

      locs.map do |l|
        # Not by name alone: a method of the same name in another file is not this module's.
        name = l.path == __FILE__ && LEAN_NAMES[l.base_label.to_s.delete_prefix(\"init_\").sub(/_(lean|Loop)!\\z/, \"\")]
        name ? \"#{l.path}:#{l.lineno}:in '#{name}'\" : l.to_s
      end
    end
"
  -- Not for every thread at once: a call counts holders in the converted value, and two threads would lose counts.
  -- Not more than two values of each type, the last argument and the last result: they stay in memory until replaced.
  -- Not the last result alone: an app may try several calls on one state.
  | .recall => "    # Not left in place during a call: a signal handler that calls Lydite would count holders in the same values.
    # Not on a frozen thread: Ruby refuses to store anything there.
    def take_memo
      thread = ::Thread.current
      return {} if thread.frozen?

      memo = thread[MEMO]
      thread[MEMO] = nil
      memo || {}
    end

    def put_memo(memo)
      thread = ::Thread.current
      thread[MEMO] = memo unless thread.frozen?
    end

    def recall(memo, type, data)
      last = memo[type] ||= [nil, nil]
      known, c = last[0]
      return c if SAME.bind_call(data, known)

      known, c = last[1]
      if SAME.bind_call(data, known)
        last[0] = last[1]
        return c
      end

      # Not checked after converting: another thread may change the Data and then freeze it.
      return yield unless ::Ractor.shareable?(data)

      c = yield.freeze
      # Not two assignments: a `Timeout` between them would pair a value with the conversion of another.
      last[0] = [data, c]
      c
    end

    def remember(memo, type, c)
      pair = [yield, c.freeze]
      (memo[type] ||= [nil, nil])[1] = pair
      pair[0]
    end
    MEMO = :\"#{name}.memo\"
    # Not `data.equal?`: a class may define its own.
    SAME = ::BasicObject.instance_method(:equal?)
    private_constant :MEMO, :SAME
"
  | .snapshot => "    # Not the caller's object: an `each` of its own may yield other entries once the checks are done.
    def snapshot(table, type) = type === table && !plain?(table, type) ? copy(table, yield, own: true) : table

    # Not `dup`: `each` may reuse one String, at any depth, for all of its entries.
    # Not a value of another type than `shape`: its `each` must not run before the checks refuse it.
    # Not a nested table's own `each` (`own`): the checks read one in a plain table directly.
    # Not a table by `eql?`: keys equal in Ruby (`0.0` and `-0.0`) may differ in Lean.
    def copy(v, shape, own: false)
      return ::String.new(v) if ::String === v

      type, first, second = shape
      return v unless type && type === v

      if type == ::Array
        ::Array.new(v).map.with_index(1) { |e, i| copy(e, shape.size == 2 ? first : shape[i]) }
      elsif type == ::Hash
        out = {}.compare_by_identity
        add = proc do |k, e|
          raise ::ArgumentError, \"Hash yields #{k.inspect} twice\" if out.key?(k = copy(k, first))

          out[k] = copy(e, second)
        end
        own ? v.each(&add) : pairs(contents(v), &add)
        out
      else
        out = ::Set.new.compare_by_identity
        (own ? v : contents(v)).each { |e| out.add?(copy(e, first)) || raise(::ArgumentError, \"Set yields #{e.inspect} twice\") }
        out
      end
    end

    # Not `table.instance_of?` or `table.singleton_methods`: the caller may define those too.
    def plain?(table, type) = INSTANCE_OF.bind_call(table, type) && SINGLETON_METHODS.bind_call(table).empty?
    INSTANCE_OF = ::Kernel.instance_method(:instance_of?)
    SINGLETON_METHODS = ::Kernel.instance_method(:singleton_methods)
    private_constant :INSTANCE_OF, :SINGLETON_METHODS
"
  | .tables => "    # Not `table.each` or `table.map`: a Hash or Set may define its own, and the conversion would see other entries than the check.
    # Not `keys` and `values`: another thread may change the Hash between the two.
    def contents(table) = (::Hash === table ? FLATTEN : TO_A).bind_call(table)
    FLATTEN = ::Hash.instance_method(:flatten)
    TO_A = ::Set.instance_method(:to_a)
    private_constant :FLATTEN, :TO_A

    # Not `each_slice`: it takes twice as long.
    def pairs(parts)
      out = ::Array.new(parts.size / 2)
      i = 0
      while i < out.size
        out[i] = yield(parts[2 * i], parts[2 * i + 1])
        i += 1
      end
      out
    end
"
  | .recallTable => "    # Not the Hash itself: the caller may change it, or a String in it, after the call.
    # Not `==`: `1 == 1.0`, and it ignores the order, which Lean code can see.
    def recall_table(memo, type, table, convert: nil, update: nil)
      parts = contents(table)
      # Not `table.size`: another thread may have shrunk the Hash since.
      return yield(convert ? values(nil, parts, convert) : parts) if parts.size > (::Hash === table ? 2 * MEMO_SIZE : MEMO_SIZE)

      last = memo[type] ||= [nil, nil]
      known, c = last[0]
      return c if same_table?(known, parts, convert)

      known, c = last[1]
      if same_table?(known, parts, convert)
        last[0] = last[1]
        return c
      end

      # Not checked after converting: another thread may change a Data and then freeze it.
      return yield(values(nil, parts, convert)) if convert && !fixed_data?(parts)

      note(parts)
      converted = values(last[0], parts, convert) if convert
      c = update && replace(table, last, parts, converted || parts, convert, update)
      c = (c || yield(converted || parts)).freeze
      # Not kept apart: a Hash that Lean refuses, or an old one, would stay in memory.
      last[0] = [parts, c, converted]
      c
    end

    def replace(table, last, parts, converted, data, update)
      last.each do |known, c|
        diff = known && (::Set === table ? set_changes(known, parts) : changes(known, parts, converted, data))
        c = diff && update.(c, *diff)
        return c if c
      end
      nil
    end

    # Not for a new key before a known one: it would have to go into the middle of a bucket.
    # Not for more than half of the values, or a quarter of the keys: a new table costs less then.
    def changes(known, parts, converted, data)
      room = parts.size / 2
      return if (parts.size - known.size).abs * 2 > room

      removed = []
      changed = []
      i = j = 0
      while j < known.size
        if i < parts.size && same_plain?(known[j], parts[i])
          unless data ? SAME.bind_call(parts[i + 1], known[j + 1]) : same_plain?(known[j + 1], parts[i + 1])
            changed << converted[i] << converted[i + 1]
            room -= 2
          end
          i += 2
        else
          removed << known[j]
          room -= 4
        end
        return if room < 0

        j += 2
      end
      [removed, changed, converted[i..]] if (parts.size - i) * 2 <= room
    end

    def set_changes(known, parts)
      room = parts.size / 4
      return if (parts.size - known.size).abs > room

      removed = []
      i = 0
      known.each do |e|
        if i < parts.size && same_plain?(e, parts[i])
          i += 1
        else
          removed << e
          return if removed.size > room
        end
      end
      [removed, parts[i..]] if removed.size + parts.size - i <= room
    end

    # Not `a.eql?(b)` for a String: one with its own `eql?` would hide a change.
    def same_plain?(a, b) = ::String === a ? STRING_EQL.bind_call(a, b) : a.eql?(b)
    STRING_EQL = ::String.instance_method(:eql?)
    private_constant :STRING_EQL

    def remember_table(memo, type, c, fresh)
      table = yield
      (memo[type] ||= [nil, nil])[1] = [note(contents(table)), c] if fresh == 1 && table.size <= MEMO_SIZE
      table
    end

    # Not `eql?` for a Data: its class may define its own, and it takes `0.0` for `-0.0`.
    def same_table?(known, parts, data)
      return known.eql?(parts) unless data
      return false unless known && known.size == parts.size

      i = 0
      while i < parts.size
        return false unless known[i].eql?(parts[i]) && SAME.bind_call(parts[i + 1], known[i + 1])

        i += 2
      end
      true
    end

    def fixed_data?(parts)
      i = 1
      while i < parts.size
        return false unless ::Ractor.shareable?(parts[i])

        i += 2
      end
      true
    end

    # Not from the converted table: it holds the values out of order.
    # Not by position alone: one added or removed entry shifts all that follow.
    # Not an index from the start: most calls keep the keys in order, and it costs a Hash of all keys.
    def values(last, parts, convert)
      old, _, known = last
      n = known ? old.size : 0
      out = ::Array.new(parts.size)
      index = nil
      i = j = 0
      while i < parts.size
        out[i] = k = parts[i]
        e = parts[i + 1]
        unless j < n && old[j].eql?(k)
          index ||= positions(old) if j < n
          j = index[k] || j if index
        end
        if j < n && old[j].eql?(k)
          out[i + 1] = SAME.bind_call(e, old[j + 1]) ? known[j + 1] : convert.(e).freeze
          j += 2
        else
          out[i + 1] = convert.(e).freeze
        end
        i += 2
      end
      out
    end

    def positions(parts)
      out = {}
      i = 0
      while i < parts.size
        out[parts[i]] = i
        i += 2
      end
      out
    end

    # Not `dup`: it keeps a String subclass, which may have its own `eql?`.
    # Not `e.frozen?`: a String may define its own. Not a bound `frozen?`: it takes three times as long.
    # Not `map!`: YJIT runs a `while` several times faster, and a call with a new Hash pays for this.
    def note(parts)
      i = 0
      while i < parts.size
        e = parts[i]
        parts[i] = ::String.new(e).freeze if ::String === e && !(::Ractor.shareable?(e) && e.instance_of?(::String))
        i += 1
      end
      parts
    end

    # Not without a limit: a value stays in memory until another replaces it: up to 200 bytes an entry plus its text twice, and any Data with its converted form.
    MEMO_SIZE = 100_000
    private_constant :MEMO_SIZE
"
  | .text => "    # Not `v.dup` or `v.encoding`: a String may define its own.
    # Not `String.new(v)`: it takes twice as long.
    def text(v)
      s = \"#{v}\"
      s.encoding == ::Encoding::UTF_8 ? s : s.encode(::Encoding::UTF_8)
    end
"
  | .heldText => "    # Not always a copy: it took most of the time spent converting a Data.
    # Not a subclass of String: Lean code would call its methods.
    # Not trusting the encoding: a Data from `YAML.unsafe_load` can be given other Strings and then frozen.
    def held_text(v, held) = held && v.instance_of?(::String) && v.encoding == ::Encoding::UTF_8 ? v : text(v)
"
  | .bare => "    # Not a frozen String as it is: it would keep its own methods, and Lean code would call them.
    # Not `+v`: it may be one of them.
    # Not `v.frozen?` alone: that may be one too.
    # Not a String of a subclass: a Data keeps its class, and `held_text` copies it.
    def bare(v) = (::Ractor.shareable?(v) || v.frozen?) && v.instance_of?(::String) ? \"#{v}\" : v
"
  -- Not `new`: Lean already proved a result, and running its conditions again can cost more than the call.
  | .build => "    INITIALIZE = ::Data.instance_method(:initialize)

    # Not keyword arguments: Ruby would copy them into a second Hash.
    def build(type, fields)
      v = type.allocate
      INITIALIZE.bind_call(v, fields)
      v
    end

    # Not `v.class`: a class may define its own.
    def rebuild(v, fields) = build(CLASS.bind_call(v), fields)
    CLASS = ::Kernel.instance_method(:class)
    private_constant :CLASS
"
  -- Not `\"#\{v}\"`: it copies every byte, where `b` shares them.
  | .binary => "    def binary(v) = BYTES.bind_call(v)
    BYTES = ::String.instance_method(:b)
    private_constant :BYTES
"
  | .charStart => "    def char_start?(s, i) = i < s.bytesize && s.getbyte(i) & 0xC0 != 0x80
"
  -- Not raising off a character start: Lean returns its default Char, 'A'.
  | .charAt => "    def char_at(s, i)
      return 65 unless i < s.bytesize

      b = s.getbyte(i)
      return b if b < 0x80
      return 65 if b < 0xC0

      s.byteslice(i, b < 0xE0 ? 2 : b < 0xF0 ? 3 : 4).ord
    end
"
  -- Not through `char_at`: the first byte alone gives the width, and most text is ASCII.
  | .nextPos => "    def next_pos(s, i)
      return i + 1 unless i < s.bytesize

      b = s.getbyte(i)
      i + (b < 0xC0 ? 1 : b < 0xE0 ? 2 : b < 0xF0 ? 3 : 4)
    end
"
  | .prevPos => "    def prev_pos(s, i)
      return i - 1 if i > s.bytesize

      i -= 1
      i -= 1 while i > 0 && s.getbyte(i) & 0xC0 == 0x80
      [i, 0].max
    end
"
  -- Not clamping to the nearest character: Lean yields \"\" for a start off a character start, and
  -- runs to the end of the string for such an end.
  | .extract => "    def extract(s, b, e)
      return \"\" unless b < e && char_start?(s, b)

      s.byteslice(b, (char_start?(s, e) ? e : s.bytesize) - b)
    end
"
  | .copySlice => "    def copy_slice(src, from, dest, at, len)
      # Not `byteslice(from, len)` alone: a Nat may be too large for it.
      size = src.bytesize
      part = from < size ? src.byteslice(from, [len, size].min) : \"\"
      at = dest.bytesize if at > dest.bytesize
      dest = +dest
      dest.bytesplice(at, [part.bytesize, dest.bytesize - at].min, part)
      dest
    end
"
  -- Not `bytesplice`: on a multibyte String it takes time in the String's length.
  | .stringSet => "    def string_set(s, i, c)
      return s unless char_start?(s, i)

      # Not through `pack` for ASCII over ASCII: the packed String and its byte walk were most of the allocations of a `String.map`.
      if c < 0x80 && s.getbyte(i) < 0x80
        s = +s
        s.setbyte(i, c)
        return s
      end

      char = [c].pack(\"U\")
      width = next_pos(s, i) - i
      return s.byteslice(0, i) + char + s.byteslice(i + width..) unless char.bytesize == width

      s = +s
      # Not `each_byte.with_index`: the Enumerator is an allocation per call.
      k = i
      char.each_byte do |b|
        s.setbyte(k, b)
        k += 1
      end
      s
    end
"
  | .stringHash => s!"    HASHES = \{}
    private_constant :HASHES

    # Not computed each time: a map operation hashes its key again, and texts repeat their words.
    def string_hash(s)
      # Not long Strings: a hit has to read all of it, and the table would keep them.
      return hash_bytes(s) if s.bytesize > 64

      HASHES[s] || begin
        # Not a smaller limit: a text with more different words than this empties the table over and over.
        HASHES.clear if HASHES.size >= 16384
        # Not `s` itself: Lean may write to it, and a slice keeps the whole text alive.
        HASHES[(s + \"\").freeze] = hash_bytes(s)
      end
    end

    # Not whole 64-bit Integers: Ruby allocates one for each step, about 3 times slower under YJIT.
    def hash_bytes(s)
      n = s.bytesize
      a = n * 0x5bd1e995
      lo = a & 0xffffffff ^ 11
      hi = (a >> 32) + n * 0xc6a4a793 & 0xffffffff
      e = n & ~7
      if e > 0
        words = s.unpack(\"L<*\")
        i = 0
        while i < e >> 2
          l = words[i]
          h = words[i + 1]
{mulHash "h" "l" "          "}          l ^= h >> 15
{mulHash "h" "l" "          "}          lo ^= l
          hi ^= h
{mulHash "hi" "lo" "          "}          i += 2
        end
      end
      if e < n
        shift = 0
        while e < n
          if shift < 32
            lo ^= s.getbyte(e) << shift
          else
            hi ^= s.getbyte(e) << (shift - 32)
          end
          shift += 8
          e += 1
        end
{mulHash "hi" "lo" "        "}      end
      lo ^= hi >> 15
{mulHash "hi" "lo" "      "}      hi << 32 | lo ^ hi >> 15
    end
"
  | .mixHash => "    def mix_hash(h, k)
      m = 0xc6a4a7935bd1e995
      k = k * m & 0xffffffffffffffff
      (h ^ k ^ (k >> 47) ^ m) * m & 0xffffffffffffffff
    end
"
  | .bucket => "    def bucket(h, mask)
      high = h >> 32
      # Not all bits of `h`: such a mask drops them, and without them no later step allocates.
      h &= 0xffffffffffff if mask <= 0xffffffff
      h ^= high
      (h ^ h >> 16) & mask
    end
"
  | .nextWhile => "    def next_while(s, f, i)
      i = next_pos(s, i) while i < s.bytesize && apply(f, char_at(s, i)) == 1
      i
    end
"
  | .nameEq => "    def name_eq(a, b)
      until a.equal?(b)
        return false unless a.is_a?(Ctor) && b.is_a?(Ctor) && a.tag == b.tag && a.f1 == b.f1

        a = a.f0
        b = b.f0
      end
      true
    end
"
  -- Not `to_s`: Lean prints six decimals, and spells infinity `inf`.
  -- Not `format("%f")`: Ruby rounds the shortest decimal form, so 6146.4354945000005 gives ...494 where C gives ...495.
  | .floatStr => "    def float_str(x)
      return \"NaN\" if x.nan?
      return x > 0 ? \"inf\" : \"-inf\" if x.infinite?

      digits = (x.abs.to_r * 1_000_000).round(half: :even).to_s.rjust(7, \"0\")
      \"#{x.negative? || (x.zero? && 1.0 / x < 0) ? \"-\" : \"\"}#{digits[0...-6]}.#{digits[-6..]}\"
    end
"
  -- Not `**` alone: Ruby answers a negative base with a fractional exponent in Complex, C with NaN,
  -- or with what +infinity gives when the base is -infinity.
  | .floatPow => "    def float_pow(x, y) = (x**y).then { |r| r.is_a?(::Float) ? r : x.infinite? ? x.abs**y : ::Float::NAN }
"
  -- Not `[a, b].max`: IEEE 754 orders -0.0 below 0.0, and the `number` forms skip a NaN.
  | .floatPick => "    def float_pick(a, b, max, number)
      return number ? (a.nan? ? b : a) : ::Float::NAN if a.nan? || b.nan?

      (a == b ? 1.0 / a > 0 : a > b) == max ? a : b
    end
"
  -- Not the Integer `ceil`, `floor` and `round` give: Lean keeps a Float, NaN, infinity and the sign of zero.
  | .whole => "    def whole(x) = x.finite? ? yield.to_f.then { |r| r.zero? ? x * 0.0 : r } : x
"
  | .domain => "    def domain
      yield
    rescue ::Math::DomainError
      ::Float::NAN
    end
"
  -- Not `pack` alone: it sends anything above the largest single to infinity, where C rounds to nearest.
  | .sliceText => "    NAT = /\\A[0-9]+(?:_[0-9]+)*\\z/
    INT = /\\A-?[0-9]+(?:_[0-9]+)*\\z/

    def slice_text(s) = s.f0.byteslice(s.f1, s.f2 - s.f1)
"
  -- Not Ruby's default calendar: it is Julian before 1582, and Lean's is Gregorian throughout.
  | .date => "    def gregorian(d) = ::Date.jd(d.jd, ::Date::GREGORIAN)

    def lean_date(d) = gregorian(d).then { |g| Ctor3.new(0, g.year, g.month, g.day) }

    def ruby_date(c) = ::Date.new(c.f0, c.f1, c.f2, ::Date::GREGORIAN)
"
  | .time => "    def utc(t) = ::Time.at(t.to_i, t.nsec, :nsec, in: \"UTC\")

    # Not `to_i` and `nsec` as they are: before 1970 Lean counts both parts down from zero.
    def lean_time(t)
      s = t.to_i
      n = t.nsec
      s < 0 && n > 0 ? Ctor2.new(0, s + 1, n - 1_000_000_000) : Ctor2.new(0, s, n)
    end

    def ruby_time(c) = ::Time.at(c.f0, c.f1, :nsec, in: \"UTC\")
"
  -- Not `strip`: Lean trims only space, tab, CR and LF.
  | .trimSlice => "    def trim_slice(s)
      str = s.f0
      a = s.f1
      b = s.f2
      a += 1 while a < b && TRIMMED.include?(str.getbyte(a))
      b -= 1 while b > a && TRIMMED.include?(str.getbyte(b - 1))
      Ctor3.new(0, inc(str), a, b)
    end

    TRIMMED = [32, 9, 13, 10].freeze
"
  | .splitOn => "    def split_on(s, sep, from)
      parts = []
      while (k = s.byteindex(sep, from))
        parts << s.byteslice(from, k - from)
        from = k + sep.bytesize
      end
      parts << s.byteslice(from, s.bytesize - from)
      list_of(parts)
    end
"
  | .splitSlices => "    # Not an empty separator, nor a search that stopped inside one: only Lean's loop knows how to go on.
    def search_start?(iter) = Ctor2 === iter && Ctor4 === iter.f1 && iter.f1.f3 == 0

    def split_slices(s, base, limit, iter, acc)
      out = own(acc)
      sep = slice_text(iter.f1.f0)
      # Not a search of all of `s`: past the end of a slice it could read the whole text for nothing.
      text = base == 0 && limit == s.bytesize ? s : s.byteslice(base, limit - base)
      from = iter.f0
      # Not `from`: the search may be ahead of the part it is in.
      at = iter.f1.f2
      inc(s)
      while (k = text.byteindex(sep, at))
        out << Ctor3.new(0, s, base + from, base + k)
        from = at = k + sep.bytesize
      end
      out << Ctor3.new(0, s, base + from, limit)
      dec(iter)
      out
    end
"
  -- Not new cells for a list only it holds: like Lean, it turns those cells around in place.
  | .reverseOnto => "    def reverse_onto(list, acc)
      until ::Integer === list
        rest = list.f1
        if list.rc == 1
          list.f1 = acc
          acc = list
        else
          head = list.f0
          inc(rest)
          inc(head)
          dec(list)
          acc = Ctor2.new(1, head, acc)
        end
        list = rest
      end
      acc
    end
"
  -- Not `inspect` or `dump`: they also escape `#{` and write control characters in Ruby's way.
  | .quote => "    QUOTED = [*0..31, 127].to_h { |b| [b.chr, ::Kernel.format(\"\\\\x%02x\", b)] }
      .merge(\"\\n\" => \"\\\\n\", \"\\t\" => \"\\\\t\", \"\\\\\" => \"\\\\\\\\\", \"\\\"\" => \"\\\\\\\"\").freeze

    # Not `gsub` for every String: most have nothing to escape, and it takes 3 times as long as the check.
    def quote(s)
      s = s.gsub(/[\\x00-\\x1f\\x7f\\\\\"]/, QUOTED) if s.match?(/[\\x00-\\x1f\\x7f\\\\\"]/)
      \"\\\"#{s}\\\"\"
    end
"
  -- Not recursive: the `Format` of a list is as deep as the list is long, and Lean's code overflows Ruby's stack.
  -- Not lists of groups and items: `todo` holds the group, indent and format of each item, the next one last,
  -- and `flat` and `fill` say how each group breaks its lines. Group 0 is outside all groups.
  | .pretty => s!"    def pretty(format, width, indent, column)
      int = ::Integer
      out = +\"\"
      todo = [0, indent, format]
      flat = [false]
      fill = [false]
      until todo.empty?
        f = todo.pop
        indent = todo.pop
        g = todo.pop
        wide = false
        while true
          if int === f
            break if f == {formatTag .nil}

            if flat[g] && (!fill[g] || (flat[g] = fits?(todo, flat, g, false, width - 1, column)))
              out << \" \"
              column += 1
            else
              column = indent.clamp(0..)
              out << \"\\n\" << \" \" * column
              flat[g] = fits?(todo, flat, g, false, width, column) if fill[g]
            end
            break
          end

          case f.tag
          when {formatTag (.append .nil .nil)}
            todo.push(g, indent, f.f1)
            f = f.f0
            wide = false
          when {formatTag (.text "")}
            s = f.f0
            unless (i = s.byteindex(\"\\n\"))
              out << s
              column += s.length
              break
            end

            out << s.byteslice(0, i)
            column = indent.clamp(0..)
            out << \"\\n\" << \" \" * column
            f = Ctor1.new({formatTag (.text "")}, s.byteslice(i + 1, s.bytesize))
            next if g.zero?

            todo.push(g, indent, f)
            flat[g] = fits?(todo, flat, g, !fill[g], width, column)
            break
          when {formatTag (.group .nil)}
            f0 = f.f0
            unless flat[g]
              g += 1
              fill[g] = f.scalars[{scalarKey 1 0}] == {Std.Format.FlattenBehavior.fill.ctorIdx}
              # Not measured and then walked again: most groups fit, and their text is known once measured.
              # Not measured when `wide`: this group is all there is in one that did not fit.
              line = fill[g] ? nil : !wide && flat_text(f0, (width - column).clamp(0..))
              if line && fits?(todo, flat, nil, false, width - line.length, column)
                out << line
                column += line.length
                break
              end

              if line.nil?
                todo.push(g, indent, f0)
                flat[g] = fits?(todo, flat, g, !fill[g], width, column)
                break
              end
              flat[g] = false
              wide = !line
            end
            f = f0
          when {formatTag (.nest 0 .nil)}
            indent += f.f0
            f = f.f1
          when {formatTag (.tag 0 .nil)}
            f = f.f1
          else
            break if flat[g] && f.scalars[{scalarKey 0 0}] == 0

            if column < indent
              out << \" \" * (indent - column)
              column = indent
            else
              column = indent.clamp(0..)
              out << \"\\n\" << \" \" * column
            end
            break
          end
        end
      end
      out
    end

    # Not a String when the text is over `room` or has a line break, and nil when an `align` needs the column.
    def flat_text(f, room)
      int = ::Integer
      out = +\"\"
      rest = []
      while true
        if int === f
          if f != {formatTag .nil}
            out << \" \"
            room -= 1
          end
        else
          case f.tag
          when {formatTag (.append .nil .nil)}
            rest << f.f1
            f = f.f0
            next
          when {formatTag (.text "")}
            s = f.f0
            out << s
            room -= s.length
          when {formatTag (.group .nil)}
            f = f.f0
            next
          when {formatTag (.nest 0 .nil)}, {formatTag (.tag 0 .nil)}
            f = f.f1
            next
          else
            return if f.scalars[{scalarKey 0 0}] != 0
          end
        end
        return false if room < 0
        return !out.include?(\"\\n\") && out if rest.empty?

        f = rest.pop
      end
    end

    # Not the whole rest: as in Lean, it is enough to reach a line break or run out of columns.
    def fits?(todo, flat, group, flatten, width, column)
      int = ::Integer
      flat[group] = flatten if group
      room = width > column ? width - column : 0
      top = todo.size
      rest = []
      while top > 0
        f = todo[top - 1]
        # Not the room at each leaf: Lean measures an `align` from the room its item started with.
        start = room + column - todo[top - 2]
        g = todo[top - 3]
        flatten = flat[g]
        top -= 3
        while true
          if int === f
            if f != {formatTag .nil}
              return true unless flatten

              room -= 1
            end
          else
            case f.tag
            when {formatTag (.append .nil .nil)}
              rest.push(flatten, start, f.f1)
              f = f.f0
              next
            when {formatTag (.text "")}
              s = f.f0
              if (i = s.byteindex(\"\\n\"))
                return !(flatten && g == group) && s.byteslice(0, i).length <= room
              end
              room -= s.length
            when {formatTag (.group .nil)}
              flatten = true
              f = f.f0
              next
            when {formatTag (.nest 0 .nil)}
              start -= f.f0
              f = f.f1
              next
            when {formatTag (.tag 0 .nil)}
              f = f.f1
              next
            else
              unless flatten && f.scalars[{scalarKey 0 0}] == 0
                return true if room >= start

                room = 2 * room - start
              end
            end
          end
          return false if room < 0
          break if rest.empty?

          f = rest.pop
          start = rest.pop
          flatten = rest.pop
        end
      end
      true
    end
"
  | .f32 => "    def f32(x) = [x.abs < 3.4028235677973366e38 ? x.clamp(-3.4028234663852886e38, 3.4028234663852886e38) : x].pack(\"f\").unpack1(\"f\")
"
  -- Not `Rational#to_f`: a single-precision result rounded through a double can land one step off.
  | .roundFloat => "    def round_float(r, bits, emin)
      return 0.0 if r.zero?

      a = r.abs.to_r
      e = a.numerator.bit_length - a.denominator.bit_length
      e -= 1 if a < 2**e
      e = [e - bits + 1, emin].max
      ::Math.ldexp((e >= 0 ? a / 2**e : a * 2**-e).round(half: :even).to_f, e) * (r <=> 0)
    end
"
  -- Not `a * b + c`: C's fma rounds once, so the product keeps every bit.
  | .fma => "    def fma(a, b, c, bits, emin)
      return a.finite? && b.finite? ? c : a * b + c unless a.finite? && b.finite? && c.finite?

      r = a.to_r * b.to_r + c.to_r
      return a.zero? || b.zero? ? a * b + c : 0.0 if r.zero?

      round_float(r, bits, emin)
    end
"
  | .closure => "    Closure = ::Struct.new(:fn, :arity, :fixed) do
      def parts = fixed
    end
"
  -- Not handing over captured values as owned: a shared closure is called again with the same ones.
  | .apply => "    def apply(f, *args)
      f.fixed.each(&:freeze) if f.frozen?
      all = f.fixed + args
      return Closure.new(f.fn, f.arity, all) if all.size < f.arity
      return f.fn.call(*all) if all.size == f.arity

      apply(f.fn.call(*all.first(f.arity)), *all.drop(f.arity))
    end

    # Not `apply` for an exact call: packing the arguments into new Arrays costs more than the call.
    def apply1(f, a)
      fixed = f.fixed
      return apply(f, a) unless f.arity == fixed.size + 1
      return f.fn.call(a) if fixed.empty?

      # Not the splat or `each` for one captured value: on a frozen closure both cost more than the call.
      if fixed.size == 1
        c = fixed[0]
        c.freeze if f.frozen?
        return f.fn.call(c, a)
      end

      fixed.each(&:freeze) if f.frozen?
      f.fn.call(*fixed, a)
    end

    def apply2(f, a, b)
      fixed = f.fixed
      return apply(f, a, b) unless f.arity == fixed.size + 2
      return f.fn.call(a, b) if fixed.empty?

      if fixed.size == 1
        c = fixed[0]
        c.freeze if f.frozen?
        return f.fn.call(c, a, b)
      end

      fixed.each(&:freeze) if f.frozen?
      f.fn.call(*fixed, a, b)
    end
"
  | .stream => "    def stream(stream)
      Ctor.of(0, [
        Closure.new(->(_) { io { stream.flush; 0 } }, 1, []),
        Closure.new(->(n, _) { io { (stream.read(n) || \"\").b } }, 2, []),
        Closure.new(->(bytes, _) { io { stream.write(bytes); 0 } }, 2, []),
        Closure.new(->(_) { get_line(stream) }, 1, []),
        Closure.new(->(s, _) { io { stream.write(s); 0 } }, 2, []),
        Closure.new(->(_) { stream.tty? ? 1 : 0 }, 1, [])
      ])
    end
"
  -- Not handing over any bytes read: Lean code relies on a String being valid UTF-8.
  | .getLine => "    def get_line(stream)
      io do
        line = (stream.gets || \"\").dup.force_encoding(::Encoding::UTF_8)
        raise ::IOError, \"invalid UTF-8 encoding\" unless line.valid_encoding?

        line
      end
    end
"
  -- Not one kind for every failure: Lean code matches on the constructors of `IO.Error`.
  | .io => "    def io(path = nil)
      Ctor1.new(0, yield)
    rescue ::SystemCallError, ::IOError => e
      Ctor1.new(1, io_error(e, path))
    end

    def io_error(e, path)
      return Ctor1.new(" ++ errorTag (.userError "") ++ ", e.message) unless e.is_a?(::SystemCallError) && e.errno

      details = e.class.new.message
      file = path ? Ctor1.new(1, path.dup) : 0
      tag, objs =
        case e
        when ::Errno::ENOENT then path ? [" ++ errorTag (.noFileOrDirectory "" 0 "") ++ ", [path.dup, details]] : [" ++ errorTag (.noSuchThing none 0 "") ++ ", [0, details]]
        when ::Errno::EEXIST then [" ++ errorTag (.alreadyExists none 0 "") ++ ", [file, details]]
        when ::Errno::EACCES, ::Errno::EPERM then [" ++ errorTag (.permissionDenied none 0 "") ++ ", [file, details]]
        when ::Errno::EISDIR, ::Errno::ENOTDIR then [" ++ errorTag (.inappropriateType none 0 "") ++ ", [file, details]]
        when ::Errno::EINVAL then [" ++ errorTag (.invalidArgument none 0 "") ++ ", [file, details]]
        when ::Errno::ENOSPC, ::Errno::EMFILE, ::Errno::ENFILE then [" ++ errorTag (.resourceExhausted none 0 "") ++ ", [file, details]]
        when ::Errno::ENOTEMPTY then [" ++ errorTag (.unsatisfiedConstraints 0 "") ++ ", [details]]
        else [" ++ errorTag (.otherError 0 "") ++ ", [details]]
        end
      Ctor.of(tag, objs).tap { |c| c.scalars![objs.size * " ++ toString (scalarKey 1 0) ++ "] = e.errno }
    end
"
  | .handle => "    class Handle
      attr_reader :io

      # Not buffered: Lean closes a file when the last reference goes, Ruby only at a later GC.
      def initialize(path, mode)
        @io = ::File.open(path, mode)
        @io.sync = true
      end

      # Not freezing: `freeze` marks a value as shared, and a frozen File cannot be read or written.
      def freeze = self
    end
"
  | .once => "    # Not Monitor: it is a library, and generated code loads none.
    ONCE = ::Thread::Mutex.new

    # Not a lock per declaration: one initializer may read another, and one reentrant lock cannot deadlock on that.
    def once(&) = ONCE.owned? ? yield : ONCE.synchronize(&)
"
  | .metadata => "    def metadata(path, follow)
      io(path) do
        stat = follow ? ::File.stat(path) : ::File.lstat(path)
        time = ->(t) { Ctor1.new(0, t.to_i).tap { |c| c.scalars![" ++ toString (scalarKey 1 0) ++ "] = t.nsec } }
        Ctor2.new(0, time.(stat.atime), time.(stat.mtime)).tap do |m|
          m.scalars![" ++ toString (scalarKey 2 0) ++ "] = stat.size
          m.scalars![" ++ toString (scalarKey 2 8) ++ "] = stat.nlink
          m.scalars![" ++ toString (scalarKey 2 16) ++ "] = stat.directory? ? 0 : stat.file? ? 1 : stat.symlink? ? 2 : 3
        end
      end
    end
"
  | .ref => "    class Ref
      attr_reader :value

      def initialize(value)
        @value = value
      end

      # Not freezing: `freeze` marks a value as shared, and a shared reference is still written.
      def freeze = self

      # Not leaving the value counted in a reference every thread can reach: two threads would lose updates of its counts.
      def parts
        @persist = true
        [@value]
      end

      def put(value)
        @value = @persist ? Lydite.persist(value) : value
        0
      end

      def swap(value)
        old = @value
        @value = @persist ? Lydite.persist(value) : value
        old
      end
    end
"
  -- Not a Closure called on each `get`: Lean runs a thunk once and keeps the value.
  | .thunk => "    class Thunk
      def initialize(fn, value = nil)
        @fn = fn
        @value = value
      end

      # Not freezing: `freeze` marks a value as shared, and the first `get` still stores the value.
      def freeze = self

      # Not persisting a value not computed yet: `get` does it, once the thunk is known to be reachable from every thread.
      def parts
        @persist = true
        @fn ? [] : [@value]
      end

      def keep(v) = @persist ? Lydite.persist(v) : v.freeze

      # Not running the function again after it raised: it may have changed its captures in place, so a rerun gives another value.
      # Not re-raising an interrupt such as Timeout's: outside its block it would end the thread.
      def self.poison(e)
        err = e.is_a?(::StandardError) ? e : ::RuntimeError.new(\"thunk was interrupted earlier by #{e.class}\")
        Closure.new(->(_) { raise err, cause: nil }, 1, [])
      end

      def get
        return @value unless @fn

        # Not unlocked: two threads would both run the function, and the second sees captures the first changed in place.
        # Not a lock per thunk: a thunk may read an initializer that forces a thunk, and two locks taken in opposite orders deadlock.
        # Not `synchronize` when already locked: it raises on a lock this thread holds.
        # Not a method for the run, nor a rescue on `get`: a method adds a frame per nested thunk, and a rescue outside the lock
        # would poison a thunk this thread only waited for, or let another thread rerun it first.
        if ONCE.owned?
          fn = @fn
          begin
            # Not handing out the value as owned: every later `get` returns the same one.
            @value = keep(Lydite.apply(fn, 0))
            @fn = nil
          rescue ::Exception => e
            @fn = Thunk.poison(e) if @fn.equal?(fn)
            raise
          end
        else
          ONCE.synchronize do
            if (fn = @fn)
              begin
                @value = keep(Lydite.apply(fn, 0))
                @fn = nil
              rescue ::Exception => e
                @fn = Thunk.poison(e) if @fn.equal?(fn)
                raise
              end
            end
          end
        end
        @value
      end
    end
"

-- Not `partial`: `all.length` rounds always reach the fixpoint.
def close (hs : List Helper) : List Helper :=
  all.foldl (fun acc _ => (acc ++ acc.flatMap deps).eraseDups) hs

def emit (hs : List Helper) : String :=
  let used := close hs
  let code := all.filter used.contains |>.map code
  if code.isEmpty then "" else "  module Lydite\n    extend self\n\n" ++ "\n".intercalate code ++ "  end\n"

end Helper

end Lydite
