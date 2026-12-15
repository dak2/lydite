<p align="center"><img src="docs/assets/lydite-wordmark.svg" alt="Lydite" width="320"></p>

# Lydite

Lydite is a compiler that turns Lean functions into plain Ruby, with RBS signatures alongside. Write and prove them in Lean; your Ruby app runs the output with no Lean and no extra gem.

> Lydite is the touchstone once used to test gold. Here Lean's proofs test the Ruby.

Design document: [design](docs/design.md).

## Status

Early development; nothing is released yet. `lydite` compiles functions over `Nat`, `Int`, `UInt8`–`UInt64`, `USize`, `Bool`, `String`, `Char`, `List`, `Array`, structures, inductives and closures, including branches and recursion; self tail calls run as loops, and constants are computed once.

```sh
lydite compile My.Module -o out            # every definition of the module
lydite compile My.Module My.f My.g -o out  # only these
```

Run it in the Lake project that builds `My.Module`: it runs `lake build`, then reads the module from the build. Without names, each definition written in the module becomes a method if it can. A `private def` is left out; one that cannot be compiled or has no Ruby name is left out with a warning instead of stopping the run. Reading it runs the `initialize` blocks of the modules it imports, as `lean` does. This writes `out/my/module.rb` and its signatures `out/my/module.rbs`. The Ruby file needs Ruby 4.0+ and is self-contained: no gem or runtime file to load. Functions over `Nat`, `Int`, the fixed-width integers, `Fin n`, subtypes with a decidable condition, `Float`, `Bool`, `String`, `Char`, `ByteArray`, `Unit`, structures, inductives, and `Option`, `List`, `Array` and tuples of them get snake_case methods that take Ruby values and check them; for any other function `lydite` prints a warning naming the type that keeps it internal. A trailing Lean default argument with a literal value (`(fuel : Nat := 1000)`) can be omitted in Ruby, and so can a structure field with one (`qty : Nat := 1`). Structures become `Data` classes, nested like their namespaces (`Shop.Account` is `My::Module::Shop::Account`). A structure with type parameters is one class (`Box Nat` and `Box String` are both `Box`, `Box[Integer]` and `Box[String]` in RBS); its fields are checked by the function that takes it. `List` and `Array` are Ruby Arrays, copied on the way in and out, and so are Strings; `Std.HashMap` and `Std.TreeMap` are Hashes, copied the same way; a `ByteArray` is a binary String; `Option` is the value or `nil`, so a nested `Option (Option α)` stays internal. A tuple is a flat Array (`Nat × Bool × String` is `[1, true, "x"]`). An inductive whose constructors have no fields is a Symbol (`Color.red` is `:red`, `Ordering.lt` is `:lt`). Any other inductive is a module with one `Data` class per constructor (`Shape.circle 2` is `Shape::Circle.new(r: 2)`); an unnamed field is `arg0`, `arg1`, ... A function returning `Except ε α` returns the `α` or raises `My::Module::Lydite::Error`, whose `value` is the `ε`. A function returning `IO α` runs when its method is called: `IO.println` writes to `$stdout`, and an `IO.Error` raises `IOError`. A `Data` keeps frozen copies of its Strings and Arrays:

```ruby
require_relative "out/my/module"

My::Module.sum_squares(2, 3) # => 13
My::Module.sum_squares(-1, 3) # ArgumentError

p = My::Module::Point.new(x: 1, y: 2)
My::Module.point_add(p, p) # => #<data My::Module::Point x=2, y=4>
My::Module::Point.new(x: -1, y: 0) # ArgumentError
```

[docs/supported.md](docs/supported.md) lists every supported type and how it maps.

An out-of-bounds `xs[i]!` or `xs.set!` raises `IndexError`, like Ruby's `fetch`, and `panic!` raises `My::Module::Lydite::Panic` with Lean's message; native Lean prints a message and continues with a default value.

Recursion other than a self tail call uses Ruby's stack, which overflows (`SystemStackError`) at roughly 10,000 levels; Lean itself goes much deeper. Prefer tail-recursive or library functions (`foldl`, `map`) for long lists, or give Ruby a bigger stack when it starts: `RUBY_THREAD_VM_STACK_SIZE=268435456 ruby app.rb` reaches 100,000 levels and more.

## Development

Needs elan and Ruby 4.0+. `bundle exec rake` builds `test/lean`, runs the cases in `test/lean/Cases.lean` natively, compiles them with `lydite`, and checks that Ruby gives the same results.

## License

[MIT](LICENSE.txt)
