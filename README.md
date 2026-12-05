# lydite

Compile Lean functions to plain Ruby. Prove in Lean, run in Ruby, with no Lean at runtime.

Status: milestone 1 of the design. Nat, Bool, structures, inductives and List work; String, Array, fixed-width integers, Float, the Ruby-facing layer and the CLI come next.

## How it works

1. `lydite-gen` (Lean) imports your compiled module, collects the IR (`Lean.IR.Decl`) of the requested functions and everything they call, and writes one Ruby module.
2. The `lydite` gem provides the runtime the generated code calls: constructor objects, closures, and Lean's `extern` primitives such as `lean_nat_add`.

```sh
lake exe lydite-gen My.Module MyModule My.f My.g -o my_module.rb
```

```ruby
require "lydite"
require_relative "my_module"

Lydite::Generated::MyModule.l_My_f(3, 4)
```

Methods take and return the internal representation for now (`Integer` for Nat, `0`/`1` for Bool, `Lydite::Runtime::Ctor` for constructors with fields). `ENTRYPOINTS` maps Lean names to method names.

## Generated code

- IR `case` becomes `case/when`. A join point jumped to once is inlined; otherwise the function runs as a `while` loop over states. Self tail calls loop instead of recursing.
- Constants are evaluated on first use and cached.
- A module needing an extern the runtime lacks raises `Lydite::Runtime::MissingExtern` at load, naming it.
- `panic!` raises `Lydite::Runtime::Panic`.

## Limits

- No reference counting yet, so nothing is updated in place; Array pushes copy.
- Deep non-tail recursion can raise `SystemStackError`.

## Development

Requires elan (the toolchain comes from `lean-toolchain`) and Ruby 4.0+.

```sh
bundle install
bundle exec rake   # builds test/lean, records native Lean results, generates Ruby, runs tests
```

`test/lean/Cases.lean` lists the differential cases. Each runs natively in Lean and through the generated Ruby; results must match.
