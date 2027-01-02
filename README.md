<p align="center"><img src="docs/assets/lydite-wordmark.svg" alt="Lydite" width="320"></p>

# Lydite

Lydite is a compiler that turns Lean functions into plain Ruby, with RBS signatures alongside. Write and prove them in Lean; your Ruby app runs the output with no Lean and no extra gem.

> Lydite is the touchstone once used to test gold. Here Lean's proofs test the Ruby.

Design document: [design](docs/design.md).

## Getting started

Nothing is released yet, so build `lydite` from this repository. It needs [elan](https://github.com/leanprover/elan) (Lean 4.37.1) to compile and Ruby 4.0+ to run the output.

```sh
git clone https://github.com/dak2/lydite && cd lydite
lake build   # the compiler is .lake/build/bin/lydite; put it on your PATH
```

1. Make a Lake project for your Lean code, outside the Lydite checkout, with the same `lean-toolchain`:

   ```sh
   cd .. && mkdir shop && cd shop
   cp ../lydite/lean-toolchain .
   cat > lakefile.toml <<'EOF'
   name = "shop"

   [[lean_lib]]
   name = "Shop"
   EOF
   ```

   Then write `Shop.lean`:

   ```lean
   namespace Shop

   structure Item where
     name : String
     price : Nat
     qty : Nat

   def total (items : List Item) : Nat :=
     items.foldl (fun sum i => sum + i.price * i.qty) 0

   def cheapest (items : List Item) : Option Item :=
     items.foldl (fun best i => if best.any (·.price ≤ i.price) then best else some i) none

   theorem total_nil : total [] = 0 := rfl

   end Shop
   ```

2. Compile it from the project's root. `lydite` runs `lake build`, then reads the module from the build.

   ```sh
   lydite compile Shop -o out
   ```

   This writes `out/shop.rb` and its signatures `out/shop.rbs` from every definition of the module. The Ruby file is self-contained: no gem or runtime file to load. Lean doc comments (`/-- ... -/`) on functions, types and fields come along as comments, so Ruby editors show them. To compile only some definitions, name them (`lydite compile Shop Shop.total -o out`); each run replaces both files, or, if writing fails, leaves the previous pair as it was. To put several modules in one file, add them with `--with` (`lydite compile Billing --with Shipping -o out`): their definitions join the first module's namespace (`Shipping.quote` becomes `Billing.shipping_quote`), so a type both use, such as `Common.Money`, is one Ruby class that passes between them. A method whose Lean code depends on `sorry` or on an axiom of your own gets a warning: Lean has not fully proved it. So does a theorem of the module that does, whether or not a method uses it. With `--strict`, a definition that would be left out or get such a warning fails the run instead and nothing is written, which suits CI. With `--check`, it compiles and reports but writes nothing. With `--verify`, it writes nothing and fails if the files in the output directory are missing or differ from what the run would write, so CI can catch Ruby that was not regenerated after a Lean change; pass the same names and `--with` as when compiling. With `--json`, the run prints one JSON object instead (`ok`, `files`, `methods`, `exports` with each method's Lean `decl`, Ruby `method` such as `Shop.total`, `doc` (its Lean doc comment, if any), `params` (`name`, `type`, its Lean type `lean`, `optional`), `conditions` on them, `returns`, `raises` and `error_value` (the type of `Lydite::Error#value`), with types written as in the `.rbs` file; `types` with how to build each class or Symbol those methods use; `skipped` with each definition's `decl`, `kind`, `reason` and `source`: its `module`, `line` (from 1) and `column` (from 0), as Lean reports them; `unproved` with the `decl`, `axioms` (`sorryAx` for `sorry`) and `source` of each method that depends on `sorry` or an axiom; `unproved_theorems` with the same for each theorem (`null` when definitions are named: theorems are not checked then); and, when `--verify` fails on them, `stale` with the files out of date), for editors and agents; `kind` is one of `no_code`, `unsupported_type`, `unchecked_condition`, `bad_name`, `unsupported_code`, `unknown_name` (with `suggestions`).

3. Call it from Ruby. Arguments are checked on the way in.

   ```ruby
   require_relative "out/shop"

   tea = Shop::Item.new(name: "tea", price: 300, qty: 2)
   cup = Shop::Item.new(name: "cup", price: 250, qty: 1)
   Shop.total([tea, cup])    # => 850
   Shop.cheapest([tea, cup]) # => #<data Shop::Item name="cup", price=250, qty=1>
   Shop.cheapest([])         # => nil
   Shop.total([1])           # ArgumentError: items[0] must be a Shop::Item, got 1
   Shop::Item.new(name: "tea", price: -1, qty: 1) # ArgumentError: price must be a non-negative Integer (Nat), got -1
   ```

A fuller example module, with its Ruby caller, is in [examples/shop](examples/shop). [examples/booking](examples/booking) is a small app whose Lean side proves that no two reservations clash.

## What becomes a method

Without names, each definition written in the module becomes a snake_case method if it can (`Shop.Item.isFree` is `Shop.item_is_free`). A `private def`, and a `where` or `let rec` function inside a definition, is left out. A definition that cannot be compiled, has no Ruby name, or uses a type Ruby cannot pass is left out with a warning that says why; with names given, the first two stop the run instead. Reading a module runs the `initialize` blocks of the modules it imports, as `lean` does.

| Lean | Ruby |
| --- | --- |
| `Nat`, `Int`, `UInt8`..`UInt64`, `Int8`..`Int64`, `Fin n`, `BitVec n` | `Integer`, range-checked |
| `Float`, `Float32`, `Bool`, `String`, `Char`, `Unit` | `Float`, `true`/`false`, `String`, one-character `String`, `nil` |
| `Rat` | `Rational` (`1/10r`) |
| `Std.Time.PlainDate`, `Std.Time.Timestamp` | `Date`, `Time` (in UTC on the way out) |
| `ByteArray` | binary `String` |
| `List α`, `Array α`, `Vector α n` | `Array`, copied on the way in and out (a `Vector` size-checked) |
| `Std.HashMap α β`, `Std.TreeMap α β` | `Hash`, copied on the way in and out |
| `Std.HashSet α`, `Std.TreeSet α` | `Set`, copied on the way in and out |
| `α × β × γ` | flat `Array` (`[1, true, "x"]`) |
| `Option α` | the value or `nil` (a nested `Option (Option α)` stays internal) |
| structure | `Data` class, nested like its namespace (`Shop.Account` is `Shop::Account`; one the module declares outside its namespace nests under it too) |
| inductive without fields | `Symbol` (`Color.red` is `:red`) |
| other inductive | module with one `Data` class per constructor (`Shape.circle 2` is `Shape::Circle.new(r: 2)`; an unnamed field is `arg0`, `arg1`, ...); type parameters are fine (`Tree Nat`) |
| subtype, proof field or proof parameter with a decidable condition | the value, checked (`ArgumentError`) |
| `Except ε α` result | the `α`, or raises `<Module>::Lydite::Error` whose `value` is the `ε` |
| `IO α` result | runs when called; an `IO.Error` raises `IOError` |

A trailing default argument with a literal value (`(fuel : Nat := 1000)`) can be omitted in Ruby, and so can a structure field with one (`qty : Nat := 1`). A `Data` keeps frozen copies of its Strings, Arrays, Hashes and Sets. [docs/supported.md](docs/supported.md) has the full list, [what a Ruby caller can rely on](docs/supported.md#calling-from-ruby) (copies, `nil`, every exception it may raise, the `--json` report), and the differences from native Lean.

`<Module>::Lydite.backtrace(e)` gives an exception's backtrace with Lean declaration names (`Shop.total`, `List.foldl, specialized for Shop.total`) in place of generated method names.

## Limits

- An out-of-bounds `xs[i]!` or `xs.set!` raises `IndexError`, like Ruby's `fetch`, and `panic!` raises `<Module>::Lydite::Panic` with Lean's message; native Lean prints a message and continues with a default value.
- A function that calls itself at most once per call, like most recursion over a list, continues as a loop after at most 64 levels, and memory is its only limit: such a call that never returns fills memory instead of raising. Other recursion (two self calls in one call, a walk down a tree, functions calling each other) uses Ruby's stack, which overflows at roughly 6,000 levels (750 inside a `Fiber`) and raises `<Module>::Lydite::StackOverflow` (a `StandardError` naming the function, or the `new` whose condition ran); Lean itself goes much deeper. For more, give Ruby a bigger stack when it starts: `RUBY_THREAD_VM_STACK_SIZE=268435456 ruby app.rb` reaches 100,000 levels and more (`RUBY_FIBER_VM_STACK_SIZE` for fibers).
- With YJIT on Ruby 4.0.0 to 4.0.5, a function that holds over about 250 values at once (such as a list literal of 300 computed elements) can give wrong results: a Ruby bug ([22074](https://bugs.ruby-lang.org/issues/22074)), fixed in 4.0.6.

## Development

Needs elan and Ruby 4.0+. `bundle exec rake` builds `test/lean`, runs the cases in `test/lean/Cases.lean` natively, compiles them with `lydite`, and checks that Ruby gives the same results. It does the same for the realistic programs in `test/lean/Programs` (text, collections, JSON, an interpreter, numerics), each compiled with `--strict`.

The cases include 400 random ones from a fixed seed. `LYDITE_SEED=7 LYDITE_RANDOM=3000 bundle exec rake` tries other inputs; a failure names its function and arguments, and the same seed reproduces it.

`bundle exec rake bench` times those programs at larger sizes in Ruby and in native Lean, and shows the change since the previous run (`RUBYOPT=--yjit` for YJIT). Each workload reports the median of `RUNS` passes (default 3), each in a fresh process. To compare two Lydite builds, copy `tmp` before the change and pass it as `BASE`: `cp -r tmp /tmp/base`, change Lydite, then `BASE=/tmp/base bundle exec rake bench` times both in alternation.

## License

[MIT](LICENSE.txt)
