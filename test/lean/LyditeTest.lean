import Lydite

open Lean Lydite

#guard (rubyModuleName `Fixture.Sub).toOption == some "Fixture::Sub"
#guard (rubyModuleName `Fixture.sub).toOption == none

def extern (n : String) (args : List String) : Option String :=
  (Prelude.externs.lookup n).map (expandExternPattern · args)

#guard extern "lean_nat_sub" ["a", "b"] == some "a > b ? a - b : 0"
#guard extern "lean_nat_dec_eq" ["a", "b"] == some "a == b ? 1 : 0"
#guard extern "lean_nat_nope" [] == none
