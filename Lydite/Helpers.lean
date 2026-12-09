namespace Lydite

-- Not String names: a misspelled helper would compile and fail only when the Ruby runs.
inductive Helper where
  | ctor | tag | listOf | arrayOf | own | shared | some | panic | closure | apply
  deriving BEq, Repr

namespace Helper

def all : List Helper := [.ctor, .tag, .listOf, .arrayOf, .own, .shared, .some, .panic, .closure, .apply]

def deps : Helper → List Helper
  | .listOf => [.ctor]
  | .apply => [.closure]
  | .ctor | .tag | .closure | .arrayOf | .own | .shared | .some | .panic => []

-- Not a separate runtime file: generated Ruby carries only the helpers it uses.
def code : Helper → String
  | .ctor => "    # Not a Data: IR may write fields of a constructor it owns.
    class Ctor
      attr_accessor :tag
      attr_reader :objs, :scalars

      def initialize(tag, objs)
        @tag = tag
        @objs = objs
        @scalars = {}
      end

      def ==(other)
        other.is_a?(Ctor) && tag == other.tag && objs == other.objs && scalars == other.scalars
      end
      alias eql? ==

      def hash = [tag, objs, scalars].hash

      def inspect = \"#<ctor #{tag} #{objs.inspect}#{scalars.empty? ? \"\" : \" #{scalars.inspect}\"}>\"
    end
"
  | .tag => "    def tag(x) = x.is_a?(Integer) ? x : x.tag
"
  | .listOf => "    def list_of(arr) = arr.reverse_each.inject(0) { |tail, x| Ctor.new(1, [x, tail]) }
"
  | .arrayOf => "    def array_of(list)
      out = []
      until list.is_a?(Integer)
        out << list.objs[0]
        list = list.objs[1]
      end
      out
    end
"
  -- Not always copying: an Array that was never frozen has one owner, so it is updated in place.
  | .own => "    def own(arr) = arr.frozen? ? arr.dup : arr
"
  -- Not returning the element as is: the Array still holds it, so it now has two owners.
  | .shared => "    def shared(x) = x.instance_of?(Array) ? x.freeze : x
"
  | .some => "    def some(o) = o.is_a?(Integer) ? nil : o.objs[0]
"
  | .panic => "    class Panic < StandardError; end
"
  | .closure => "    Closure = Struct.new(:fn, :arity, :fixed)
"
  | .apply => "    def apply(f, *args)
      all = f.fixed + args
      return Closure.new(f.fn, f.arity, all) if all.size < f.arity
      return f.fn.call(*all) if all.size == f.arity

      apply(f.fn.call(*all.first(f.arity)), *all.drop(f.arity))
    end
"

-- Not `partial`: `all.length` rounds always reach the fixpoint.
def close (hs : List Helper) : List Helper :=
  Nat.repeat (fun acc => (acc ++ acc.flatMap deps).eraseDups) all.length hs

def emit (hs : List Helper) : String :=
  let used := close hs
  let code := all.filter used.contains |>.map code
  if code.isEmpty then "" else "  module Lydite\n    extend self\n\n" ++ "\n".intercalate code ++ "  end\n"

end Helper

end Lydite
