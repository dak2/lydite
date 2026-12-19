# Shop example

A small order module in Lean, called from Ruby.

```sh
lydite compile Shop -o out --strict
ruby app.rb   # prints expected.txt
```

`Shop.lean` uses enums, structures with defaults, inductives, `Except`, `Float`, `Ordering`, `StateM`, `Std.HashMap` and `Std.TreeMap`; `out/shop.rbs` shows how each appears in Ruby.
