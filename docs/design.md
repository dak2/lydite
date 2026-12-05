# Design

## Principles

- **Proved in Lean, run in Ruby.** Specifications and proofs stay in Lean. Lydite turns the functions into Ruby that apps call directly.
- **One executable.** `lydite` is a single native binary, installed with brew and the like.
- **Generate only what Lean accepts.** `lydite` runs `lake build` first, so a module whose proofs fail produces nothing.
- **Read Lean's IR, not its source.** The compiler is written in Lean, loads the built environment and reads `Lean.IR.Decl`, where types and proofs are already erased. It reuses Lean's compiler instead of reimplementing it. Since `.olean` files are tied to the Lean version that wrote them, each Lydite release targets one Lean version: the latest stable.
- **Native Lean is the reference.** Generated code must return what the compiled Lean function returns, including big `Nat`/`Int`, fixed-width overflow, `Float` and UTF-8 `String`. Differential tests compare both on the same inputs.
- **Ruby and RBS together.** Every compiled module comes with RBS signatures derived from the Lean types, so Ruby type checkers see the same contract.
- **Self-contained Ruby output.** Each generated file carries only the helpers it uses, and simple externs become inline Ruby expressions. No runtime file, no C extension, no link to Lean's runtime. Targets Ruby 4.0+ only, so helpers can use its newest features.
- **Ruby-friendly at the edge.** Inside, values keep Lean's representation. At the public layer, structures and inductives become `Data` objects that work with `case/in`, methods are snake_case, values are immutable, and errors are Ruby exceptions. Decidable proof fields are checked when a value is built.
- **Fail at compile time, not at runtime.** A function that needs an unsupported `extern` stops compilation and names it.

## Non-goals

- **Re-checking proofs in Ruby.** Lean checks them at compile time.
- **FFI to Lean.** No linking to Lean's C runtime or calling compiled Lean from Ruby.
- **Managing toolchains.** Installing Lean is elan's job.
