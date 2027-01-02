# What Lydite supports

Lydite 0.1 reads modules built by **Lean 4.37.1** and writes Ruby for **Ruby 4.0+**.

## Lean version

Lydite reads `.olean` files, whose format changes between Lean releases, so one Lydite release works with exactly one Lean release. `lydite --version` prints it; a module built by another Lean release fails to load. Each new Lean release gets a new Lydite release.

## Public types

A function gets a Ruby method when every parameter and its result has one of these types. Other functions still compile and can be called by the ones that do; `lydite` prints a warning naming the type that keeps a function internal.

| Lean | Ruby | RBS | Checked on the way in |
|---|---|---|---|
| `Nat` | `Integer` | `Integer` | non-negative |
| `Int` | `Integer` | `Integer` | |
| `UInt8` `UInt16` `UInt32` `UInt64` `USize` | `Integer` | `Integer` | in range; `USize` is 64 bits everywhere |
| `Int8` `Int16` `Int32` `Int64` `ISize` | `Integer` | `Integer` | in range; `ISize` is 64 bits everywhere |
| `Fin n` | `Integer` | `Integer` | in `0...n`; `n` is a number known at compile time, or an expression of earlier parameters (`Fin xs.size`), checked by running it |
| `BitVec n` | `Integer` | `Integer` | in `0...2**n`; `n` must be a number known at compile time |
| `{ x : α // p x }` | the `α` value | as `α` | as `α`, then `p x` by running its `Decidable` instance; without one the function stays internal |
| `Float` | `Float` | `Float` | a Float; an Integer is rejected |
| `Float32` | `Float` | `Float` | a Float, rounded to single precision; an Integer is rejected |
| `Rat` | `Rational` (`1/10r`) | `::Rational` | a Rational; an Integer or a Float is rejected |
| `Std.Time.PlainDate` | `Date` | `::Date` | a Date without a time of day (no DateTime); the same day in the Gregorian calendar, also before 1582; to check the `.rbs`, load RBS's `date` library (`rbs -r date`) |
| `Std.Time.Timestamp` | `Time`, in UTC on the way out | `::Time` | a Time in any zone (Rails' `Time.current` too), cut to nanoseconds |
| `Bool` | `true` / `false` | `bool` | |
| `String` | `String` | `String` | valid UTF-8 |
| `String.Slice` | `String`, the text it covers | `String` | valid UTF-8; the slice is the whole String |
| `ByteArray` | binary `String` | `String` | a String of any encoding; its bytes are taken |
| `FloatArray` | `Array` of `Float` | `Array[Float]` | an Array of Floats |
| `Unit` | `nil` | `nil` | `nil`; `Option Unit` is not public |
| `Char` | one-character `String` | `String` | one character |
| `Option α` | the value or `nil` | `T?` | `Option (Option α)` is not public |
| `List α`, `Array α` | `Array` | `Array[T]` | each element |
| `Vector α n` | `Array` | `Array[T]` | size `n`, then each element; `n` is a number known at compile time, or an expression of earlier parameters (`Vector α n` after `(n : Nat)`), checked by running it |
| `Std.HashMap α β`, `Std.TreeMap α β` | `Hash`, copied on the way in and out, in Lean's iteration order; `ArgumentError` if two Ruby keys are equal in Lean, `RangeError` if two Lean keys are equal in Ruby (`0.0`, `-0.0`) | `Hash[K, V]` | each key and value |
| `Std.HashSet α`, `Std.TreeSet α` | `Set`, copied on the way in and out, in Lean's iteration order; `ArgumentError` if two Ruby elements are equal in Lean, `RangeError` if two Lean elements are equal in Ruby | `Set[T]` | each element |
| `α × β × γ` | `[a, b, c]` | `[A, B, C]` | size and each element |
| `structure` | `Data` class | `class < Data` | each field |
| `structure` with type parameters (`Box Nat`) | one `Data` class for every instance | `Box[Integer]` | each field, at the function that takes it |
| `inductive` with type parameters (`Tree Nat`) | one module and one `Data` per constructor for every instance | `Tree[Integer]` | each constructor's fields, at the function that takes it |
| inductive without fields | `Symbol` (`:red`) | `:red \| :green` | one of the names |
| inductive with fields (one constructor too, unless it is a structure) | module + a `Data` per constructor | `module`, `class < Data` | each field |
| `Except ε α` (result only) | the `α` value, or raises `<Module>::Lydite::Error` whose `value` is the `ε` | `A` | |
| `IO α`, `EIO ε α`, `BaseIO α` (result only) | runs when the method is called and returns the `α`; an `IO.Error` raises `IOError` with Lean's message, an `ε` raises `<Module>::Lydite::Error` | `A` | |

A trailing default argument, or a structure field with a default (by keyword; by position when trailing), can be omitted in Ruby when its value is a literal `Nat`, `Int`, `UIntN`, `IntN`, `Bool`, `Rat`, `String`, `Char`, `Unit`, `none`, `some` of any of these, empty `List`, `Array`, map or set (not one made with a capacity of its own), or a public structure or inductive whose fields all are such values (`{ page := 2 }`, `.percent 10`), up to 8 levels deep and 1,000 characters of Ruby.

An `abbrev` is read as the type it stands for (`abbrev UserId := Nat` is `Integer`); a plain `def` of a type is not.

Structures and inductives nest under the compiled module's Ruby module, wherever they are declared: compiling `Billing`, `Billing.Invoice` is `Billing::Invoice` and `Common.Money` from an imported module is `Billing::Common::Money`, so two compiled modules that share `Common` each get their own class. Types of Lean's library that the table does not list (`Lean.Json`) are not mapped. A structure or inductive may take type parameters when every use in a signature names them (`Box Nat`, not `Box α`) and it has no proof field: `Box.new` and `Tree::Node.new` accept any value, and the function that receives the `Box` or `Tree` checks all of it. A value parameter (`Token 3`) or an index (`Vec α n`) keeps the type internal, and so does a tuple given for `β` where a field is `α × β`. A structure that `extends` another takes the parent's fields as its own (`Employee.new(name:, salary:)`), and the parent's `new` checks them. A proof field (`pos : n > 0`) is not a Ruby field: `new` runs its condition on the other fields and raises `ArgumentError` when it fails. A condition without a `Decidable` instance keeps the type internal; one whose default check is slow can have its own instance, as in [examples/booking](../examples/booking/Booking.lean). A proof parameter of a function (`(h : i < xs.size)`) is not a Ruby parameter either: the method checks it from the parameters before it. A result whose bound or size depends on the parameters (`Fin xs.size`, `Vector α n`) is returned as a plain `Integer` or `Array`. A parameter of such a type stays internal when a later type mentions it (`(h : xs[i] > 0)`) or it sits inside a type other than one `Option` (`List (Vector α n)`); inside an `Option`, `nil` skips the check. Names follow Ruby: `Shop.Account` is `Shop::Account`, `Shop.Account.deposit` is `shop_account_deposit`, a field `maxSize` is `max_size`.

## Calling from Ruby

What a caller, human or agent, can rely on. `L` is the compiled module's `Lydite` (`Shop::Lydite`).

**Ownership.** Strings, Arrays, Hashes, Sets and tuples are copied on the way in and on the way out: changing an argument after the call, or a result, does not reach Lean. An Array's elements are read directly: methods of its own, such as `each` or `[]`, are not called. Nor are those of a Hash or Set in a field or in another value; one that is itself an argument is what its `each` yields, read once. `Data.new` keeps frozen copies of its String (as UTF-8), Array, Hash and Set fields; a Time field is kept in UTC. A `Data` that Lean did not change comes back as the same object, unless it holds, at any depth, an Array (Lean's), a map, a set, a `Float32` or a type with parameters, or is not deeply frozen (as from `YAML.unsafe_load`); those are built anew. For each such type that holds a List or is recursive, and no `String.Slice`, each fiber remembers the last argument and the last result with their Lean forms, until others replace them, so passing a state through many calls converts it once. The same goes for a Hash or Set argument of up to 100,000 entries with plain keys and values (Integers, Strings, Symbols, booleans, `nil`): it is compared with the last ones, so a change to it is seen (not when a frozen String with an `eql?` of its own says it is equal); the copies, text included, stay in memory until replaced. Values of a Hash may also be `Data` that holds, at any depth, none of the types listed above and no `String.Slice`: those must be the same objects as last time, not equal ones, and stay in memory too. When little changed (up to half of the values, or a quarter of the keys or elements, removed or added at the end), only that is converted and the remembered map or set is updated. It is built again when more changed, a key added in the middle counting all that follow; when a `HashMap` or `HashSet` changes its number of buckets, or a new key falls into a bucket of more than 8; or when its keys lack `LawfulBEq` (`HashMap`, `HashSet`), or `TransCmp` and `LawfulEqCmp` (`TreeMap`, `TreeSet`); unchanged `Data` is still reused. An updated `TreeMap` or `TreeSet` has the entries and order of a new one, but its internal tree (`m.inner`) may be balanced another way once some were removed. `new` of a type with type parameters keeps its fields as given; the method that takes it checks and copies them, and a returned one holds frozen copies. Hashing a String or `ByteArray` of up to 64 bytes, as a map key say, keeps a copy of it, shared by all threads, until 16,384 others have replaced it.

**Conditions.** Lydite checks a condition on what Ruby passes in, not on what Lean returns: Lean proved it for every result. That proof is only as good as what it depends on, so `lydite` warns (and `--strict` fails) when a method, or a condition checked for its arguments, depends on `sorry` or on an axiom other than Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). `native_decide` and `bv_decide` are accepted: they trust Lean's compiler, and `lydite` runs each of them again to be sure. One that takes over 60 seconds gets the warning too; `--proof-timeout SECONDS` changes the limit. Code swapped in by `implemented_by`, `extern` or `csimp` is not looked into.

**Theorems.** When a whole module is compiled, `lydite` also warns about (and `--strict` fails on) every theorem written in it or in a `--with` module, private or not, that depends on `sorry` or such an axiom, even if no method uses it: an unfinished `total_le` says nothing about `total`. An instance of a law (`LawfulBEq`), a `def` of a proposition and an `axiom` that states one count as theorems. Data that holds a proof (an instance of a class with law fields, say) is checked only through the methods and theorems that use it, and an `example` is not checked. `native_decide` and `bv_decide` are not run again here: the build just ran them. With definitions named, theorems are not checked. Lydite cannot tell whether the theorems say enough about a method.

**`Marshal`.** `Marshal.load` runs a `Data`'s `initialize` (a subclass's own, if it has one), so it checks and freezes the fields as `new` does, in the same time, and raises `ArgumentError` for a value that no longer fits the type. A type with parameters is checked by the method that takes it, as after `new`. A field added since the dump gets its default if Ruby can leave it out. A dump made by an older Lydite loads unchecked: dump it again. Code generated by an older Lydite cannot load a new dump (`TypeError`), which matters when both share a cache. A recursive value nested thousands of levels deep (about 1,000 in a `Thread`) raises `SystemStackError`. `YAML.unsafe_load` checks nothing.

**`nil`.** `nil` is `Unit` or `none`; `some false` is `false`. A type where `nil` could mean two things (`Option (Option α)`, `Option Unit`, also through a subtype) is not public. Only a trailing argument with a literal default can be left out; an `Option` argument without one must be passed, as `nil` if need be.

**Exceptions.** Every one is a `StandardError`, except that `IO.Process.exit` exits Ruby (`SystemExit`).

| Exception | When | Message |
|---|---|---|
| `ArgumentError` | an argument or field has the wrong type or range | `<name> must be <what>, got <value>` (`items[0] must be a Shop::Item, got 1`) |
| `ArgumentError` | a subtype, proof field or proof parameter condition fails | `<name> must satisfy <condition>, got <value>`, `<Type> must satisfy <condition>`, `arguments must satisfy <condition>` |
| `ArgumentError` | two keys of a Hash, or elements of a Set, given as an argument are equal in Lean | `Hash has keys that are distinct in Ruby but equal in Lean`, `Set has elements that are distinct in Ruby but equal in Lean` |
| `IndexError` | `xs[i]!`, `set!`, `ByteArray.get!`, `FloatArray.get!` out of bounds | `index <i> outside of array bounds: <range>`, `index <i> outside of byte array bounds: <size>`, `index <i> outside of float array bounds: <size>` |
| `L::Panic` | `panic!` | `PANIC at <function> <module>:<line>:<column>: <message>` |
| `L::Error` | an `Except` or `EIO ε` result is an error | `<error>`: the error if it is a String, else its `inspect`; `value` is the error itself |
| `IOError` | an `IO` result fails, or an `initialize` declaration fails | `<message>`: Lean's message for the `IO.Error` |
| `RangeError` | two keys of a returned map, or elements of a returned set, are equal in Ruby | `map has keys that are distinct in Lean but equal in Ruby`, `set has elements that are distinct in Lean but equal in Ruby` |
| `L::StackOverflow` | Ruby's stack runs out, in a method or in the `new` of a type with a condition (named as `` `<Type>.new` ``) | `` `<function>` ran out of Ruby's stack <...>; set RUBY_THREAD_VM_STACK_SIZE (bytes), or RUBY_FIBER_VM_STACK_SIZE in a Fiber, to raise the limit ``; `cause` is the `SystemStackError` |

`L.backtrace(e)` gives a backtrace with Lean declaration names. Threads: see the last points of [Differences from native Lean](#differences-from-native-lean).

**Doc comments.** The Lean doc comment of a function, structure, inductive or inductive's constructor becomes a comment above its Ruby and RBS definition; that of a structure field appears in the RBS only. An inductive that becomes Symbols has no definition in Ruby, so its doc comment appears only in `--json`.

**`--json`.** Check `ok` first; a failed run may still list `exports`. Each export's `method` is the Ruby call, `doc` is its Lean doc comment if it has one, `params` are positional in order, `optional` means it can be left out, and types are written as in the `.rbs` file. `lean` is the Lean type with abbreviations unfolded, which tells `Nat`, `UInt8` and `Fin 7` apart where `type` says `Integer`, and `conditions` are the Lean propositions checked on the arguments, in Lean's names (`maxSize` for `max_size`; a constant keeps its name). A size that depends on another argument appears there, not in `lean`: `i : Fin xs.size` is a `Nat` with `i < xs.size`. `types` lists the module's classes and Symbols that the exports use; its `decl` is the name that `lean` mentions. An entry has one of:

- `new`, the Ruby call (`Shop::Item.new`) that takes `fields` by keyword or in order (the same keys as `params`; an optional field before a required one can be left out only by keyword) and checks `conditions`
- `constructors`, each an entry with its own `new`
- `symbols`, the values without their colon

In a class with type parameters (`"type": "Box[A]"`), its fields refer to them by those names, in both `type` and `lean`.

`raises` lists only what the result type raises (`IOError`, `L::Error`), and `error_value` is the type of `L::Error#value` for that method; any method may still raise `ArgumentError`, `IndexError`, `L::Panic` or `L::StackOverflow` as above. When `--verify` finds files missing or out of date, `stale` lists them. `unproved` lists the methods that depend on `sorry` (`sorryAx`) or an axiom; they are exported all the same. `unproved_theorems` lists such theorems, and is `null` when they were not checked (definitions were named, or the run failed earlier). In `unproved`, `timed_out` names the axioms whose check ran out of time. An entry of these or of `skipped` has a `source` when Lean knows where the definition is.

## Inside functions

Beyond the public types, compiled code may use closures, `Thunk`, `Std.HashMap`, `Std.HashSet`, `Lean.Json` with derived `ToJson`/`FromJson`, `for` loops, `Id.run do` blocks, `IO.println`/`IO.print`/`IO.eprintln` and the standard streams (Ruby's `$stdout`, `$stderr`, `$stdin`), `IO.Ref`/`ST.Ref`, `runST`, `IO.monoMsNow`, `Timestamp.now`, files and directories (`IO.FS.readFile`, `writeFile`, `lines`, `Handle`, `withFile`, `readDir`, `createDir`, `removeFile`, `rename`, `metadata`, `pathExists`), `IO.getEnv`, `IO.currentDir`, `IO.sleep`, `IO.Process.exit`, `dbgTrace`, `try`/`catch`, `toString`, `s!"..."` and `panic!`.

A runtime function that Lean itself defines with `@[export]` (such as the `Substring.Raw` ones behind `Name` printing) runs as that Lean definition.

## Differences from native Lean

- `panic!` raises `<Module>::Lydite::Panic`; an out-of-bounds `xs[i]!` raises `IndexError`. Native Lean prints a message and continues with a default value. `ByteArray.get!` and `FloatArray.get!` raise `IndexError` too, where native Lean returns 0 without a message.
- A file is written without buffering and closed when Ruby collects it, not when Lean's last reference goes.
- A failed system call becomes the `IO.Error` constructor for the common error numbers (`ENOENT`, `EEXIST`, `EACCES`, `EPERM`, `EISDIR`, `ENOTDIR`, `EINVAL`, `ENOSPC`, `EMFILE`, `ENOTEMPTY`) and `otherError` for the rest.
- A panic is a Ruby exception: Lean's `try`/`catch` does not see it and `finally` blocks are skipped; native Lean continues and runs them.
- `Float` and `Float32` functions other than `sqrt` and `fma` (`sin`, `log`, `cbrt`, `pow`, ...) use Ruby's `Math` and may differ from native Lean in the last bit, as they do between platforms.
- An `initialize` declaration is set on its first use, not when the file is loaded; one that fails raises `IOError` there and runs again on the next use. An `initialize do` block without a name does not run.
- A `Task` runs to its end where it is spawned, on the caller's thread, so nothing runs in parallel. Pure tasks give the same results as native Lean. Effects run in spawn order, `IO.waitAny` always returns the first task, `IO.cancel` does nothing and `IO.hasFinished` is always true. A task that waits for work started after it (polling an `IO.Ref`, say) never finishes.
- Methods may be called from several Ruby threads: arguments are copied at the entry, and an `initialize` declaration or a shared `Thunk` runs once (a thunk whose function raised, say on `Timeout` or a stack overflow, raises on every later use instead of running again; one stopped by `Thread#kill` runs again). An `IO.Ref` kept in an `initialize` declaration is shared by all threads; using it from two threads at once can raise or lose updates. Ractors are not supported.
- An Array or structure with one holder is updated in place, as in native Lean, so update loops stay linear. Every step also counts holders, which plain Ruby pays for: run with `ruby --yjit` for speed (2-4x faster on text and record code).
- `String.toList`, `String.splitOn`, `toList` or `toArray` of a `String.split` by a `String`, `trimAscii`, `isNat`, `isInt`, `toNat?` and `toInt?` (on a `String.Slice`), and `replace` and `contains` with a `String` or `String.Slice` pattern, run as Ruby string methods instead of Lean's character loops, `List.reverse` as one Ruby loop, and `repr` text (`Std.Format.pretty`, `String.quote`) by a Ruby renderer without recursion, with the same results.
- A list from `String.toList` that is only read from front to back (`countP`, `foldl`, `any`, `for`, or your own recursion on `c :: cs`) is never built: the loop reads an Array of code points. `filter` and `map` over it, one after the other or into `String.ofList`, use Arrays in the same way. A list that is kept is built as usual.
- A function that calls itself at most once per call is limited only by memory: after at most 64 levels it continues as a loop. Other recursion (two self calls in one call, a walk down a tree, mutual recursion) uses Ruby's stack and overflows near 6,000 levels, or near 750 inside a `Fiber` (as in fiber-based servers), raising `<Module>::Lydite::StackOverflow`; starting Ruby with `RUBY_THREAD_VM_STACK_SIZE=268435456` (bytes), or `RUBY_FIBER_VM_STACK_SIZE` for fibers, raises that past 100,000. A chain of thunks, each forcing the previous one, overflows near 1,800.

## Not supported yet

Child processes, promises, and file locks. Using one inside a function is a compile error that names the missing piece; using one only in a signature keeps that function internal.
