namespace Shared

structure Money where
  cents : Int
  deriving BEq

inductive Tag where
  | label (s : String)
  | blank

structure Pos where
  n : Nat
  pos : n > 0

end Shared
