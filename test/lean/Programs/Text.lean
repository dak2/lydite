import Std.Data.HashMap

namespace Programs.Text

private def csvInput (n : Nat) : String :=
  "\n".intercalate ((List.range n).map fun i => s!"{i}, {i * 2},-{i % 7}")

def csvSum (n : Nat) : String :=
  let total := (csvInput n).splitOn "\n" |>.foldl (init := (0 : Int)) fun acc line =>
    line.splitOn "," |>.foldl (init := acc) fun acc cell => acc + (cell.trimAscii.copy.toInt?.getD 0)
  toString total

private def prose (n : Nat) : String :=
  let words := #["lorem", "ipsum", "dolor", "sit", "amet", "Élan", "naïve", "über", "日本語", "x"]
  " ".intercalate ((List.range n).map fun i => words[(i * 7 + i / 3) % words.size]!)

def wordFreq (n : Nat) : String :=
  let counts := (prose n).splitOn " " |>.foldl (init := (∅ : Std.HashMap String Nat)) fun m w =>
    m.insert w (m.getD w 0 + 1)
  let top := counts.toArray.qsort (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1))
  ", ".intercalate (top.toList.map fun (w, c) => s!"{w}={c}")

def caesar (n : Nat) : String :=
  let s := (prose n).map fun c => if c.isLower then Char.ofNat ((c.toNat - 97 + 3) % 26 + 97) else c
  s!"{s.length} {s.take 40}"

def palindromes (n : Nat) : String :=
  let isPalin (s : String) : Bool :=
    let cs := s.toList.filter Char.isAlphanum |>.map Char.toLower
    cs == cs.reverse
  let phrases := (List.range n).map fun i =>
    let half := s!"No, {i} sir é"
    if i % 3 == 0 then half ++ String.ofList half.toList.reverse else half ++ half
  toString (phrases.filter isPalin |>.length)

def replaceWords (n : Nat) : String :=
  let s := ((prose n).replace "ipsum" "IPSUM").replace "o" "0"
  s!"{s.length} {s.contains "IPSUM"} {(s.drop (s.length / 2)).take 30}"

def keyValues (n : Nat) : String :=
  let input := ";".intercalate ((List.range n).map fun i => if i % 5 == 0 then s!"bad{i}" else s!" k{i} = v{i * i} ")
  let pairs := input.splitOn ";" |>.filterMap fun kv => match kv.splitOn "=" with
    | [k, v] => some (k.trimAscii.copy, v.trimAscii.copy)
    | _ => none
  s!"{pairs.length} {pairs.getLast?}"

def wrapText (n : Nat) : String :=
  let (lines, cur) := (prose n).splitOn " " |>.foldl (init := (#[], "")) fun (ls, cur) w =>
    if cur.length + w.length + 1 > 30 && !cur.isEmpty then (ls.push cur, w)
    else (ls, if cur.isEmpty then w else cur ++ " " ++ w)
  let lines := if cur.isEmpty then lines else lines.push cur
  s!"{lines.size} {lines.back?}"

end Programs.Text
