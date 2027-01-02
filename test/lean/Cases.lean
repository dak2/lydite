import Fixture

open Lean (Name)
open Fixture

class Observe (α : Type) where
  shape : String
  json : α → String

open Observe

def jsonList (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"
def jsonStr (s : String) : String := "\"" ++ s ++ "\""

instance : Observe Nat := ⟨jsonStr "nat", toString⟩
instance : Observe Int := ⟨jsonStr "int", toString⟩
instance : Observe UInt8 := ⟨jsonStr "nat", toString⟩
instance : Observe UInt16 := ⟨jsonStr "nat", toString⟩
instance : Observe UInt32 := ⟨jsonStr "nat", toString⟩
instance : Observe UInt64 := ⟨jsonStr "nat", toString⟩
instance : Observe USize := ⟨jsonStr "nat", toString⟩
def jsonText (s : String) : String :=
  jsonStr (s.foldl (fun acc c =>
    acc ++ if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
      else if c.toNat < 32 then "\\u00" ++ String.ofList ((Nat.toDigits 16 (c.toNat + 256)).drop 1) else c.toString) "")

instance : Observe String := ⟨jsonStr "string", jsonText⟩
instance : Observe Char := ⟨jsonStr "nat", fun c => toString c.toNat⟩
instance : Observe Float := ⟨jsonStr "float", fun a => toString a.toBits⟩
instance : Observe Rat := ⟨"{\"name\":\"\",\"ind\":[[\"mk\",[\"int\",\"nat\"]]]}",
  fun q => s!"\{\"ctor\":\"mk\",\"fields\":[{q.num},{q.den}]}"⟩
instance : Observe Bool := ⟨jsonStr "bool", fun b => if b then "true" else "false"⟩

-- Not covering scalar constructor fields (Bool, UInt*): the Ruby decoder reads object fields only.
def indShape (ctors : List (String × List String)) (name := "") : String :=
  s!"\{\"name\":{jsonStr name},\"ind\":{jsonList (ctors.map fun (n, fs) => jsonList [jsonStr n, jsonList fs])}}"
def ctorJson (name : String) (fields : List String := []) : String :=
  s!"\{\"ctor\":{jsonStr name},\"fields\":{jsonList fields}}"

instance {α : Type} [Observe α] : Observe (List α) where
  shape := s!"\{\"list\":{shape α}}"
  json xs := jsonList (xs.map json)

instance {α : Type} [Observe α] : Observe (Array α) where
  shape := s!"\{\"array\":{shape α}}"
  json xs := jsonList (xs.toList.map json)

instance {α : Type} [Observe α] : Observe (Option α) where
  shape := indShape [("none", []), ("some", [shape α])]
  json | none => ctorJson "none" | some a => ctorJson "some" [json a]

instance {α β : Type} [Observe α] [Observe β] : Observe (α × β) where
  shape := indShape [("mk", [shape α, shape β])]
  json p := ctorJson "mk" [json p.1, json p.2]

instance : Observe Color where
  shape := indShape [("red", []), ("green", []), ("blue", [])]
  json | .red => ctorJson "red" | .green => ctorJson "green" | .blue => ctorJson "blue"

instance : Observe Point where
  shape := indShape [("mk", [shape Nat, shape Nat])]
  json p := ctorJson "mk" [json p.x, json p.y]

instance : Observe Shape where
  shape := indShape [("circle", [shape Nat]), ("rect", [shape Nat, shape Nat]), ("dot", [])]
  json
    | .circle r => ctorJson "circle" [json r]
    | .rect w h => ctorJson "rect" [json w, json h]
    | .dot => ctorJson "dot"

partial def treeJson : Tree → String
  | .leaf => ctorJson "leaf"
  | .node l v r => ctorJson "node" [treeJson l, json v, treeJson r]

instance : Observe Tree where
  shape := indShape [("leaf", []), ("node", [jsonStr "Tree", shape Nat, jsonStr "Tree"])] "Tree"
  json := treeJson

structure Val where
  shape : String
  json : String

def v {α : Type} [Observe α] (a : α) : Val := ⟨shape α, json a⟩

structure Case where
  fn : Name
  args : List Val
  result : Val

def Case.toJson (c : Case) : String :=
  let val (x : Val) := s!"\{\"shape\":{x.shape},\"value\":{x.json}}"
  s!"\{\"fn\":{jsonStr c.fn.toString},\"args\":{jsonList (c.args.map val)},\"result\":{val c.result}}"

def huge := 12345678901234567890123456789

def hugeInt : Int := 12345678901234567890123456789

-- Not one list: elaborating every case in a single literal runs out of heartbeats.
def nativeCases : List Case :=
  (["", "0", "05", "587", "1_000", "_1", "1_", "1__2", "-", "-0", "-5", "-_1", "-0_1", "+5", " 5", "5 ", "2-3", "0xff",
    "١٢", "99999999999999999999999", "  héllo \n", " \t\r\n", "a\u000Bb ", "日本 語 "].map fun s =>
    ⟨``Text.numbers, [v s], v (Text.numbers s)⟩) ++
  ([("a,b,,c,", ","), ("", ","), (",", ","), ("ababacabac", "aba"), ("aaaa", "aa"), ("here is some text ", " "),
    ("x", "xyz"), ("日本語日本", "本"), ("abc", ""), ("a--b---c", "--"), ("é,è", ","), ("aXbXc", "X")].map fun (s, p) =>
    ⟨``Text.splitBy, [v s, v p], v (Text.splitBy s p)⟩) ++
  ([("a,b,,c,", ","), ("", ","), ("", ""), (",", ","), ("ababacabac", "aba"), ("aaaaa", "aa"), ("aabaabaaab", "aaab"),
    ("x", "xyz"), ("日本語日本", "本"), ("日本", "日本"), ("abc", ""), ("a--b---c", "--"), ("é,è", ","),
    ("a,日\n,本,,\n\nab", ","), ("x--\n--y-\n-", "--")].flatMap fun (s, p) =>
    [⟨``Text.parted, [v s, v p], v (Text.parted s p)⟩, ⟨``Text.partedLines, [v s, v p], v (Text.partedLines s p)⟩] ++
    (List.range 12).map fun n => ⟨``Text.partedLater, [v s, v p, v n], v (Text.partedLater s p n)⟩) ++
  ([(0, 0, 0), (2, 2, 0), (0, 1, 1), (1, 3, 1)].map fun (b, i, j) =>
    ⟨``Text.splitFrom, [v "abab,ab", v "ab", v b, v i, v j], v (Text.splitFrom "abab,ab" "ab" b i j)⟩) ++
  ([("abc", 3), ("abc", 4), ("abc", 5), ("日本", 1), ("日本", 3)].map fun (s, i) =>
    ⟨``Text.splitStart, [v s, v "本", v i], v (Text.splitStart s "本" i)⟩) ++
  [⟨``Text.clash, [v 4], v (Text.clash 4)⟩] ++
  ([[], ["a"], ["ab", "c", "日本"], (List.range 50).map toString].map fun xs =>
    ⟨``Text.reversals, [v xs], v (Text.reversals xs)⟩) ++
  (["", " a , b ,c", ",,", "\t x\t,\ny "].map fun s => ⟨``Text.trimmedFields, [v s], v (Text.trimmedFields s)⟩) ++
  ([("", "", "k"), ("abc", "", "k"), ("aaaaa", "aa", "b"), ("hello world", "o", "\\0\\1"), ("日本語日本", "本", "#{x}"),
    ("a#{b}#{", "#{", "é"), ("ababab", "bab", ""), ("x", "xyz", "q"), ("abc", "abc", "abc")].map fun (s, p, r) =>
    ⟨``Text.replaced, [v s, v p, v r], v (Text.replaced s p r)⟩) ++
  [⟨``Text.replacedLoud, [v "abcb", v "b", v "X"], v (Text.replacedLoud "abcb" "b" "X")⟩] ++
  ([("", 0), ("abc", 1), ("aé日😀b", 0), ("aé日😀b", 1), ("日本", 1), ("😀😀", 2)].map fun (s, a) =>
    ⟨``Text.charsAndStarts, [v s, v a], v (Text.charsAndStarts s a)⟩) ++
  (["", "a", "ab", "abaab,ab1b", "12345", "é日本ab", "😀,é", "".pushn 'a' 100 ++ "b"].flatMap fun s =>
    [⟨``Text.walked, [v s], v (Text.walked s)⟩, ⟨``Text.walkedByHand, [v s], v (Text.walkedByHand s)⟩,
     ⟨``Text.walkedAndKept, [v s], v (Text.walkedAndKept s)⟩, ⟨``Text.afterComma, [v s], v (Text.afterComma s)⟩,
     ⟨``Text.restarted, [v s], v (Text.restarted s)⟩,
     ⟨``Text.filtered, [v s], v (Text.filtered s)⟩, ⟨``Text.mapped, [v s], v (Text.mapped s)⟩,
     ⟨``Text.picked, [v s, v "a日"], v (Text.picked s "a日")⟩, ⟨``Text.droppedByHand, [v s], v (Text.droppedByHand s)⟩,
     ⟨``Text.upToComma, [v s], v (Text.upToComma s)⟩, ⟨``Text.ontoOther, [v s], v (Text.ontoOther s)⟩,
     ⟨``Text.allTails, [v s], v (Text.allTails s)⟩,
     ⟨``Text.heldTwice, [v s], v (Text.heldTwice s)⟩, ⟨``Text.copiesCounted, [v s, v #[1]], v (Text.copiesCounted s #[1])⟩])

def textCases : List Case := [
  ⟨``Text.upper, [v ""], v (Text.upper "")⟩,
  ⟨``Text.upper, [v "a"], v (Text.upper "a")⟩,
  ⟨``Text.upper, [v "hello world"], v (Text.upper "hello world")⟩,
  ⟨``Text.upper, [v "  héllo wörld "], v (Text.upper "  héllo wörld ")⟩,
  ⟨``Text.upper, [v "日本 語"], v (Text.upper "日本 語")⟩,
  ⟨``Text.upper, [v "a🎉b,c,,d"], v (Text.upper "a🎉b,c,,d")⟩,
  ⟨``Text.upper, [v "12345"], v (Text.upper "12345")⟩,
  ⟨``Text.upper, [v "-42"], v (Text.upper "-42")⟩,
  ⟨``Text.upper, [v "12a"], v (Text.upper "12a")⟩,
  ⟨``Text.capitalize, [v ""], v (Text.capitalize "")⟩,
  ⟨``Text.capitalize, [v "a"], v (Text.capitalize "a")⟩,
  ⟨``Text.capitalize, [v "hello world"], v (Text.capitalize "hello world")⟩,
  ⟨``Text.capitalize, [v "  héllo wörld "], v (Text.capitalize "  héllo wörld ")⟩,
  ⟨``Text.capitalize, [v "日本 語"], v (Text.capitalize "日本 語")⟩,
  ⟨``Text.capitalize, [v "a🎉b,c,,d"], v (Text.capitalize "a🎉b,c,,d")⟩,
  ⟨``Text.capitalize, [v "12345"], v (Text.capitalize "12345")⟩,
  ⟨``Text.capitalize, [v "-42"], v (Text.capitalize "-42")⟩,
  ⟨``Text.capitalize, [v "12a"], v (Text.capitalize "12a")⟩,
  ⟨``Text.shout, [v ""], v (Text.shout "")⟩,
  ⟨``Text.shout, [v "a"], v (Text.shout "a")⟩,
  ⟨``Text.shout, [v "hello world"], v (Text.shout "hello world")⟩,
  ⟨``Text.shout, [v "  héllo wörld "], v (Text.shout "  héllo wörld ")⟩,
  ⟨``Text.shout, [v "日本 語"], v (Text.shout "日本 語")⟩,
  ⟨``Text.shout, [v "a🎉b,c,,d"], v (Text.shout "a🎉b,c,,d")⟩,
  ⟨``Text.shout, [v "12345"], v (Text.shout "12345")⟩,
  ⟨``Text.shout, [v "-42"], v (Text.shout "-42")⟩,
  ⟨``Text.shout, [v "12a"], v (Text.shout "12a")⟩,
  ⟨``Text.words, [v ""], v (Text.words "")⟩,
  ⟨``Text.words, [v "a"], v (Text.words "a")⟩,
  ⟨``Text.words, [v "hello world"], v (Text.words "hello world")⟩,
  ⟨``Text.words, [v "  héllo wörld "], v (Text.words "  héllo wörld ")⟩,
  ⟨``Text.words, [v "日本 語"], v (Text.words "日本 語")⟩,
  ⟨``Text.words, [v "a🎉b,c,,d"], v (Text.words "a🎉b,c,,d")⟩,
  ⟨``Text.words, [v "12345"], v (Text.words "12345")⟩,
  ⟨``Text.words, [v "-42"], v (Text.words "-42")⟩,
  ⟨``Text.words, [v "12a"], v (Text.words "12a")⟩,
  ⟨``Text.fields, [v ""], v (Text.fields "")⟩,
  ⟨``Text.fields, [v "a"], v (Text.fields "a")⟩,
  ⟨``Text.fields, [v "hello world"], v (Text.fields "hello world")⟩,
  ⟨``Text.fields, [v "  héllo wörld "], v (Text.fields "  héllo wörld ")⟩,
  ⟨``Text.fields, [v "日本 語"], v (Text.fields "日本 語")⟩,
  ⟨``Text.fields, [v "a🎉b,c,,d"], v (Text.fields "a🎉b,c,,d")⟩,
  ⟨``Text.fields, [v "12345"], v (Text.fields "12345")⟩,
  ⟨``Text.fields, [v "-42"], v (Text.fields "-42")⟩,
  ⟨``Text.fields, [v "12a"], v (Text.fields "12a")⟩,
  ⟨``Text.parseNat, [v ""], v (Text.parseNat "")⟩,
  ⟨``Text.parseNat, [v "a"], v (Text.parseNat "a")⟩,
  ⟨``Text.parseNat, [v "hello world"], v (Text.parseNat "hello world")⟩,
  ⟨``Text.parseNat, [v "  héllo wörld "], v (Text.parseNat "  héllo wörld ")⟩,
  ⟨``Text.parseNat, [v "日本 語"], v (Text.parseNat "日本 語")⟩,
  ⟨``Text.parseNat, [v "a🎉b,c,,d"], v (Text.parseNat "a🎉b,c,,d")⟩,
  ⟨``Text.parseNat, [v "12345"], v (Text.parseNat "12345")⟩,
  ⟨``Text.parseNat, [v "-42"], v (Text.parseNat "-42")⟩,
  ⟨``Text.parseNat, [v "12a"], v (Text.parseNat "12a")⟩,
  ⟨``Text.parseInt, [v ""], v (Text.parseInt "")⟩,
  ⟨``Text.parseInt, [v "a"], v (Text.parseInt "a")⟩,
  ⟨``Text.parseInt, [v "hello world"], v (Text.parseInt "hello world")⟩,
  ⟨``Text.parseInt, [v "  héllo wörld "], v (Text.parseInt "  héllo wörld ")⟩,
  ⟨``Text.parseInt, [v "日本 語"], v (Text.parseInt "日本 語")⟩,
  ⟨``Text.parseInt, [v "a🎉b,c,,d"], v (Text.parseInt "a🎉b,c,,d")⟩,
  ⟨``Text.parseInt, [v "12345"], v (Text.parseInt "12345")⟩,
  ⟨``Text.parseInt, [v "-42"], v (Text.parseInt "-42")⟩,
  ⟨``Text.parseInt, [v "12a"], v (Text.parseInt "12a")⟩,
  ⟨``Text.chars, [v ""], v (Text.chars "")⟩,
  ⟨``Text.chars, [v "a"], v (Text.chars "a")⟩,
  ⟨``Text.chars, [v "hello world"], v (Text.chars "hello world")⟩,
  ⟨``Text.chars, [v "  héllo wörld "], v (Text.chars "  héllo wörld ")⟩,
  ⟨``Text.chars, [v "日本 語"], v (Text.chars "日本 語")⟩,
  ⟨``Text.chars, [v "a🎉b,c,,d"], v (Text.chars "a🎉b,c,,d")⟩,
  ⟨``Text.chars, [v "12345"], v (Text.chars "12345")⟩,
  ⟨``Text.chars, [v "-42"], v (Text.chars "-42")⟩,
  ⟨``Text.chars, [v "12a"], v (Text.chars "12a")⟩,
  ⟨``Text.reversed, [v ""], v (Text.reversed "")⟩,
  ⟨``Text.reversed, [v "a"], v (Text.reversed "a")⟩,
  ⟨``Text.reversed, [v "hello world"], v (Text.reversed "hello world")⟩,
  ⟨``Text.reversed, [v "  héllo wörld "], v (Text.reversed "  héllo wörld ")⟩,
  ⟨``Text.reversed, [v "日本 語"], v (Text.reversed "日本 語")⟩,
  ⟨``Text.reversed, [v "a🎉b,c,,d"], v (Text.reversed "a🎉b,c,,d")⟩,
  ⟨``Text.reversed, [v "12345"], v (Text.reversed "12345")⟩,
  ⟨``Text.reversed, [v "-42"], v (Text.reversed "-42")⟩,
  ⟨``Text.reversed, [v "12a"], v (Text.reversed "12a")⟩,
  ⟨``Text.trimmed, [v ""], v (Text.trimmed "")⟩,
  ⟨``Text.trimmed, [v "a"], v (Text.trimmed "a")⟩,
  ⟨``Text.trimmed, [v "hello world"], v (Text.trimmed "hello world")⟩,
  ⟨``Text.trimmed, [v "  héllo wörld "], v (Text.trimmed "  héllo wörld ")⟩,
  ⟨``Text.trimmed, [v "日本 語"], v (Text.trimmed "日本 語")⟩,
  ⟨``Text.trimmed, [v "a🎉b,c,,d"], v (Text.trimmed "a🎉b,c,,d")⟩,
  ⟨``Text.trimmed, [v "12345"], v (Text.trimmed "12345")⟩,
  ⟨``Text.trimmed, [v "-42"], v (Text.trimmed "-42")⟩,
  ⟨``Text.trimmed, [v "12a"], v (Text.trimmed "12a")⟩,
  ⟨``Text.anyDigit, [v ""], v (Text.anyDigit "")⟩,
  ⟨``Text.anyDigit, [v "a"], v (Text.anyDigit "a")⟩,
  ⟨``Text.anyDigit, [v "hello world"], v (Text.anyDigit "hello world")⟩,
  ⟨``Text.anyDigit, [v "  héllo wörld "], v (Text.anyDigit "  héllo wörld ")⟩,
  ⟨``Text.anyDigit, [v "日本 語"], v (Text.anyDigit "日本 語")⟩,
  ⟨``Text.anyDigit, [v "a🎉b,c,,d"], v (Text.anyDigit "a🎉b,c,,d")⟩,
  ⟨``Text.anyDigit, [v "12345"], v (Text.anyDigit "12345")⟩,
  ⟨``Text.anyDigit, [v "-42"], v (Text.anyDigit "-42")⟩,
  ⟨``Text.anyDigit, [v "12a"], v (Text.anyDigit "12a")⟩,
  ⟨``Text.ends, [v ""], v (Text.ends "")⟩,
  ⟨``Text.ends, [v "a"], v (Text.ends "a")⟩,
  ⟨``Text.ends, [v "hello world"], v (Text.ends "hello world")⟩,
  ⟨``Text.ends, [v "  héllo wörld "], v (Text.ends "  héllo wörld ")⟩,
  ⟨``Text.ends, [v "日本 語"], v (Text.ends "日本 語")⟩,
  ⟨``Text.ends, [v "a🎉b,c,,d"], v (Text.ends "a🎉b,c,,d")⟩,
  ⟨``Text.ends, [v "12345"], v (Text.ends "12345")⟩,
  ⟨``Text.ends, [v "-42"], v (Text.ends "-42")⟩,
  ⟨``Text.ends, [v "12a"], v (Text.ends "12a")⟩,
  ⟨``Text.countA, [v ""], v (Text.countA "")⟩,
  ⟨``Text.countA, [v "a"], v (Text.countA "a")⟩,
  ⟨``Text.countA, [v "hello world"], v (Text.countA "hello world")⟩,
  ⟨``Text.countA, [v "  héllo wörld "], v (Text.countA "  héllo wörld ")⟩,
  ⟨``Text.countA, [v "日本 語"], v (Text.countA "日本 語")⟩,
  ⟨``Text.countA, [v "a🎉b,c,,d"], v (Text.countA "a🎉b,c,,d")⟩,
  ⟨``Text.countA, [v "12345"], v (Text.countA "12345")⟩,
  ⟨``Text.countA, [v "-42"], v (Text.countA "-42")⟩,
  ⟨``Text.countA, [v "12a"], v (Text.countA "12a")⟩,
  ⟨``Text.startsWith, [v "hello", v "he"], v (Text.startsWith "hello" "he")⟩,
  ⟨``Text.startsWith, [v "hello", v "lo"], v (Text.startsWith "hello" "lo")⟩,
  ⟨``Text.startsWith, [v "héllo", v "hé"], v (Text.startsWith "héllo" "hé")⟩,
  ⟨``Text.startsWith, [v "a", v "ab"], v (Text.startsWith "a" "ab")⟩,
  ⟨``Text.startsWith, [v "", v ""], v (Text.startsWith "" "")⟩,
  ⟨``Text.startsWith, [v "日本語", v "語"], v (Text.startsWith "日本語" "語")⟩,
  ⟨``Text.startsWith, [v "abc", v "abd"], v (Text.startsWith "abc" "abd")⟩,
  ⟨``Text.startsWith, [v "b", v "abc"], v (Text.startsWith "b" "abc")⟩,
  ⟨``Text.endsWith, [v "hello", v "he"], v (Text.endsWith "hello" "he")⟩,
  ⟨``Text.endsWith, [v "hello", v "lo"], v (Text.endsWith "hello" "lo")⟩,
  ⟨``Text.endsWith, [v "héllo", v "hé"], v (Text.endsWith "héllo" "hé")⟩,
  ⟨``Text.endsWith, [v "a", v "ab"], v (Text.endsWith "a" "ab")⟩,
  ⟨``Text.endsWith, [v "", v ""], v (Text.endsWith "" "")⟩,
  ⟨``Text.endsWith, [v "日本語", v "語"], v (Text.endsWith "日本語" "語")⟩,
  ⟨``Text.endsWith, [v "abc", v "abd"], v (Text.endsWith "abc" "abd")⟩,
  ⟨``Text.endsWith, [v "b", v "abc"], v (Text.endsWith "b" "abc")⟩,
  ⟨``Text.before, [v "hello", v "he"], v (Text.before "hello" "he")⟩,
  ⟨``Text.before, [v "hello", v "lo"], v (Text.before "hello" "lo")⟩,
  ⟨``Text.before, [v "héllo", v "hé"], v (Text.before "héllo" "hé")⟩,
  ⟨``Text.before, [v "a", v "ab"], v (Text.before "a" "ab")⟩,
  ⟨``Text.before, [v "", v ""], v (Text.before "" "")⟩,
  ⟨``Text.before, [v "日本語", v "語"], v (Text.before "日本語" "語")⟩,
  ⟨``Text.before, [v "abc", v "abd"], v (Text.before "abc" "abd")⟩,
  ⟨``Text.before, [v "b", v "abc"], v (Text.before "b" "abc")⟩,
  ⟨``Text.order, [v "abc", v "abd"], v (Text.order "abc" "abd")⟩,
  ⟨``Text.order, [v "b", v "abc"], v (Text.order "b" "abc")⟩,
  ⟨``Text.order, [v "a", v "ab"], v (Text.order "a" "ab")⟩,
  ⟨``Text.order, [v "ab", v "a"], v (Text.order "ab" "a")⟩,
  ⟨``Text.order, [v "", v ""], v (Text.order "" "")⟩,
  ⟨``Text.order, [v "日本", v "日本"], v (Text.order "日本" "日本")⟩,
  ⟨``Text.order, [v "é", v "z"], v (Text.order "é" "z")⟩,
  ⟨``Text.order, [v "🎉", v "語"], v (Text.order "🎉" "語")⟩,
  ⟨``Text.hasChar, [v "héllo", v 'é'], v (Text.hasChar "héllo" 'é')⟩,
  ⟨``Text.hasChar, [v "héllo", v 'e'], v (Text.hasChar "héllo" 'e')⟩,
  ⟨``Text.hasChar, [v "", v 'a'], v (Text.hasChar "" 'a')⟩,
  ⟨``Text.hasChar, [v "a🎉", v '🎉'], v (Text.hasChar "a🎉" '🎉')⟩,
  ⟨``Text.firstN, [v "", v 0], v (Text.firstN "" 0)⟩,
  ⟨``Text.firstN, [v "", v 1], v (Text.firstN "" 1)⟩,
  ⟨``Text.firstN, [v "", v 2], v (Text.firstN "" 2)⟩,
  ⟨``Text.firstN, [v "", v 9], v (Text.firstN "" 9)⟩,
  ⟨``Text.firstN, [v "héllo", v 0], v (Text.firstN "héllo" 0)⟩,
  ⟨``Text.firstN, [v "héllo", v 1], v (Text.firstN "héllo" 1)⟩,
  ⟨``Text.firstN, [v "héllo", v 2], v (Text.firstN "héllo" 2)⟩,
  ⟨``Text.firstN, [v "héllo", v 9], v (Text.firstN "héllo" 9)⟩,
  ⟨``Text.firstN, [v "日本語", v 0], v (Text.firstN "日本語" 0)⟩,
  ⟨``Text.firstN, [v "日本語", v 1], v (Text.firstN "日本語" 1)⟩,
  ⟨``Text.firstN, [v "日本語", v 2], v (Text.firstN "日本語" 2)⟩,
  ⟨``Text.firstN, [v "日本語", v 9], v (Text.firstN "日本語" 9)⟩,
  ⟨``Text.afterN, [v "", v 0], v (Text.afterN "" 0)⟩,
  ⟨``Text.afterN, [v "", v 1], v (Text.afterN "" 1)⟩,
  ⟨``Text.afterN, [v "", v 2], v (Text.afterN "" 2)⟩,
  ⟨``Text.afterN, [v "", v 9], v (Text.afterN "" 9)⟩,
  ⟨``Text.afterN, [v "héllo", v 0], v (Text.afterN "héllo" 0)⟩,
  ⟨``Text.afterN, [v "héllo", v 1], v (Text.afterN "héllo" 1)⟩,
  ⟨``Text.afterN, [v "héllo", v 2], v (Text.afterN "héllo" 2)⟩,
  ⟨``Text.afterN, [v "héllo", v 9], v (Text.afterN "héllo" 9)⟩,
  ⟨``Text.afterN, [v "日本語", v 0], v (Text.afterN "日本語" 0)⟩,
  ⟨``Text.afterN, [v "日本語", v 1], v (Text.afterN "日本語" 1)⟩,
  ⟨``Text.afterN, [v "日本語", v 2], v (Text.afterN "日本語" 2)⟩,
  ⟨``Text.afterN, [v "日本語", v 9], v (Text.afterN "日本語" 9)⟩,
  ⟨``Text.swap, [v "a-b-c", v "-", v "+"], v (Text.swap "a-b-c" "-" "+")⟩,
  ⟨``Text.swap, [v "日本語", v "本", v "ほん"], v (Text.swap "日本語" "本" "ほん")⟩,
  ⟨``Text.swap, [v "aaa", v "aa", v "b"], v (Text.swap "aaa" "aa" "b")⟩,
  ⟨``Text.swap, [v "abc", v "", v "x"], v (Text.swap "abc" "" "x")⟩,
  ⟨``Text.swap, [v "abc", v "z", v "x"], v (Text.swap "abc" "z" "x")⟩,
  ⟨``Text.rawGet, [v "aé日🎉z", v 0], v (Text.rawGet "aé日🎉z" 0)⟩,
  ⟨``Text.rawGet, [v "aé日🎉z", v 1], v (Text.rawGet "aé日🎉z" 1)⟩,
  ⟨``Text.rawGet, [v "aé日🎉z", v 2], v (Text.rawGet "aé日🎉z" 2)⟩,
  ⟨``Text.rawGet, [v "aé日🎉z", v 3], v (Text.rawGet "aé日🎉z" 3)⟩,
  ⟨``Text.rawGet, [v "aé日🎉z", v 4], v (Text.rawGet "aé日🎉z" 4)⟩,
  ⟨``Text.rawGet, [v "aé日🎉z", v 6], v (Text.rawGet "aé日🎉z" 6)⟩,
  ⟨``Text.rawGet, [v "aé日🎉z", v 8], v (Text.rawGet "aé日🎉z" 8)⟩,
  ⟨``Text.rawGet, [v "aé日🎉z", v 10], v (Text.rawGet "aé日🎉z" 10)⟩,
  ⟨``Text.rawGet, [v "aé日🎉z", v 11], v (Text.rawGet "aé日🎉z" 11)⟩,
  ⟨``Text.rawGet, [v "aé日🎉z", v 12], v (Text.rawGet "aé日🎉z" 12)⟩,
  ⟨``Text.rawGet, [v "aé日🎉z", v 40], v (Text.rawGet "aé日🎉z" 40)⟩,
  ⟨``Text.rawGet, [v "", v 0], v (Text.rawGet "" 0)⟩,
  ⟨``Text.rawNext, [v "aé日🎉z", v 0], v (Text.rawNext "aé日🎉z" 0)⟩,
  ⟨``Text.rawNext, [v "aé日🎉z", v 1], v (Text.rawNext "aé日🎉z" 1)⟩,
  ⟨``Text.rawNext, [v "aé日🎉z", v 2], v (Text.rawNext "aé日🎉z" 2)⟩,
  ⟨``Text.rawNext, [v "aé日🎉z", v 3], v (Text.rawNext "aé日🎉z" 3)⟩,
  ⟨``Text.rawNext, [v "aé日🎉z", v 4], v (Text.rawNext "aé日🎉z" 4)⟩,
  ⟨``Text.rawNext, [v "aé日🎉z", v 6], v (Text.rawNext "aé日🎉z" 6)⟩,
  ⟨``Text.rawNext, [v "aé日🎉z", v 8], v (Text.rawNext "aé日🎉z" 8)⟩,
  ⟨``Text.rawNext, [v "aé日🎉z", v 10], v (Text.rawNext "aé日🎉z" 10)⟩,
  ⟨``Text.rawNext, [v "aé日🎉z", v 11], v (Text.rawNext "aé日🎉z" 11)⟩,
  ⟨``Text.rawNext, [v "aé日🎉z", v 12], v (Text.rawNext "aé日🎉z" 12)⟩,
  ⟨``Text.rawNext, [v "aé日🎉z", v 40], v (Text.rawNext "aé日🎉z" 40)⟩,
  ⟨``Text.rawNext, [v "", v 0], v (Text.rawNext "" 0)⟩,
  ⟨``Text.rawPrev, [v "aé日🎉z", v 0], v (Text.rawPrev "aé日🎉z" 0)⟩,
  ⟨``Text.rawPrev, [v "aé日🎉z", v 1], v (Text.rawPrev "aé日🎉z" 1)⟩,
  ⟨``Text.rawPrev, [v "aé日🎉z", v 2], v (Text.rawPrev "aé日🎉z" 2)⟩,
  ⟨``Text.rawPrev, [v "aé日🎉z", v 3], v (Text.rawPrev "aé日🎉z" 3)⟩,
  ⟨``Text.rawPrev, [v "aé日🎉z", v 4], v (Text.rawPrev "aé日🎉z" 4)⟩,
  ⟨``Text.rawPrev, [v "aé日🎉z", v 6], v (Text.rawPrev "aé日🎉z" 6)⟩,
  ⟨``Text.rawPrev, [v "aé日🎉z", v 8], v (Text.rawPrev "aé日🎉z" 8)⟩,
  ⟨``Text.rawPrev, [v "aé日🎉z", v 10], v (Text.rawPrev "aé日🎉z" 10)⟩,
  ⟨``Text.rawPrev, [v "aé日🎉z", v 11], v (Text.rawPrev "aé日🎉z" 11)⟩,
  ⟨``Text.rawPrev, [v "aé日🎉z", v 12], v (Text.rawPrev "aé日🎉z" 12)⟩,
  ⟨``Text.rawPrev, [v "aé日🎉z", v 40], v (Text.rawPrev "aé日🎉z" 40)⟩,
  ⟨``Text.rawPrev, [v "", v 0], v (Text.rawPrev "" 0)⟩,
  ⟨``Text.rawValid, [v "aé日🎉z", v 0], v (Text.rawValid "aé日🎉z" 0)⟩,
  ⟨``Text.rawValid, [v "aé日🎉z", v 1], v (Text.rawValid "aé日🎉z" 1)⟩,
  ⟨``Text.rawValid, [v "aé日🎉z", v 2], v (Text.rawValid "aé日🎉z" 2)⟩,
  ⟨``Text.rawValid, [v "aé日🎉z", v 3], v (Text.rawValid "aé日🎉z" 3)⟩,
  ⟨``Text.rawValid, [v "aé日🎉z", v 4], v (Text.rawValid "aé日🎉z" 4)⟩,
  ⟨``Text.rawValid, [v "aé日🎉z", v 6], v (Text.rawValid "aé日🎉z" 6)⟩,
  ⟨``Text.rawValid, [v "aé日🎉z", v 8], v (Text.rawValid "aé日🎉z" 8)⟩,
  ⟨``Text.rawValid, [v "aé日🎉z", v 10], v (Text.rawValid "aé日🎉z" 10)⟩,
  ⟨``Text.rawValid, [v "aé日🎉z", v 11], v (Text.rawValid "aé日🎉z" 11)⟩,
  ⟨``Text.rawValid, [v "aé日🎉z", v 12], v (Text.rawValid "aé日🎉z" 12)⟩,
  ⟨``Text.rawValid, [v "aé日🎉z", v 40], v (Text.rawValid "aé日🎉z" 40)⟩,
  ⟨``Text.rawValid, [v "", v 0], v (Text.rawValid "" 0)⟩,
  ⟨``Text.rawExtract, [v "aé日🎉z", v 0, v 11], v (Text.rawExtract "aé日🎉z" 0 11)⟩,
  ⟨``Text.rawExtract, [v "aé日🎉z", v 1, v 3], v (Text.rawExtract "aé日🎉z" 1 3)⟩,
  ⟨``Text.rawExtract, [v "aé日🎉z", v 1, v 4], v (Text.rawExtract "aé日🎉z" 1 4)⟩,
  ⟨``Text.rawExtract, [v "aé日🎉z", v 2, v 6], v (Text.rawExtract "aé日🎉z" 2 6)⟩,
  ⟨``Text.rawExtract, [v "aé日🎉z", v 3, v 3], v (Text.rawExtract "aé日🎉z" 3 3)⟩,
  ⟨``Text.rawExtract, [v "aé日🎉z", v 6, v 2], v (Text.rawExtract "aé日🎉z" 6 2)⟩,
  ⟨``Text.rawExtract, [v "aé日🎉z", v 0, v 99], v (Text.rawExtract "aé日🎉z" 0 99)⟩,
  ⟨``Text.rawExtract, [v "aé日🎉z", v 10, v 11], v (Text.rawExtract "aé日🎉z" 10 11)⟩,
  ⟨``Text.rawExtract, [v "aé日🎉z", v 11, v 12], v (Text.rawExtract "aé日🎉z" 11 12)⟩,
  ⟨``Text.rawExtract, [v "aé日🎉z", v 3, v 10], v (Text.rawExtract "aé日🎉z" 3 10)⟩,
  ⟨``Text.rawSet, [v "aé日🎉z", v 0, v 'Z'], v (Text.rawSet "aé日🎉z" 0 'Z')⟩,
  ⟨``Text.rawSubstring, [v "héllo wörld", v 2], v (Text.rawSubstring "héllo wörld" 2)⟩,
  ⟨``Text.rawSubstring, [v "ab", v 2], v (Text.rawSubstring "ab" 2)⟩,
  ⟨``Text.rawSubstring, [v "", v 0], v (Text.rawSubstring "" 0)⟩,
  ⟨``Text.rawSubstring, [v "日本語 テキスト", v 2], v (Text.rawSubstring "日本語 テキスト" 2)⟩,
  ⟨``Text.rawSubstring, [v "ab cd", v 9], v (Text.rawSubstring "ab cd" 9)⟩,
  ⟨``Text.escapedName, [v "ab"], v (Text.escapedName "ab")⟩,
  ⟨``Text.escapedName, [v "a b"], v (Text.escapedName "a b")⟩,
  ⟨``Text.escapedName, [v "1x"], v (Text.escapedName "1x")⟩,
  ⟨``Text.escapedName, [v ""], v (Text.escapedName "")⟩,
  ⟨``Text.rawSet, [v "aé日🎉z", v 1, v 'e'], v (Text.rawSet "aé日🎉z" 1 'e')⟩,
  ⟨``Text.rawSet, [v "aé日🎉z", v 1, v '語'], v (Text.rawSet "aé日🎉z" 1 '語')⟩,
  ⟨``Text.rawSet, [v "aé日🎉z", v 1, v 'ü'], v (Text.rawSet "aé日🎉z" 1 'ü')⟩,
  ⟨``Text.rawSet, [v "aé日🎉z", v 3, v '本'], v (Text.rawSet "aé日🎉z" 3 '本')⟩,
  ⟨``Text.rawSet, [v "aé日🎉z", v 2, v 'x'], v (Text.rawSet "aé日🎉z" 2 'x')⟩,
  ⟨``Text.rawSet, [v "aé日🎉z", v 6, v '!'], v (Text.rawSet "aé日🎉z" 6 '!')⟩,
  ⟨``Text.rawSet, [v "aé日🎉z", v 10, v '🎉'], v (Text.rawSet "aé日🎉z" 10 '🎉')⟩,
  ⟨``Text.rawSet, [v "aé日🎉z", v 11, v 'x'], v (Text.rawSet "aé日🎉z" 11 'x')⟩
]

def ownedCases : List Case := [
  ⟨``Owned.fork, [v "ab"], v (Owned.fork "ab")⟩,
  ⟨``Owned.fork, [v ""], v (Owned.fork "")⟩,
  ⟨``Owned.forkAppend, [v "ab", v "語"], v (Owned.forkAppend "ab" "語")⟩,
  ⟨``Owned.forkSet, [v "語b"], v (Owned.forkSet "語b")⟩,
  ⟨``Owned.forkSet, [v "ab"], v (Owned.forkSet "ab")⟩,
  ⟨``Owned.selfAppend, [v "ab"], v (Owned.selfAppend "ab")⟩,
  ⟨``Owned.literal, [v 3], v (Owned.literal 3)⟩,
  ⟨``Owned.literal, [v 0], v (Owned.literal 0)⟩,
  ⟨``Owned.captured, [v "ab"], v (Owned.captured "ab")⟩,
  ⟨``Owned.element, [v (#["ab", "c"] : Array String)], v (Owned.element #["ab", "c"])⟩,
  ⟨``Owned.field, [v (("ab", 1) : String × Nat)], v (Owned.field ("ab", 1))⟩,
  ⟨``Owned.stockGrown, [v 'x'], v (Owned.stockGrown 'x')⟩,
  ⟨``Owned.stockGrown, [v 'y'], v (Owned.stockGrown 'y')⟩,
  ⟨``Owned.stockFrom, [v 0], v (Owned.stockFrom 0)⟩,
  ⟨``Owned.digits, [v 12, v '語'], v (Owned.digits 12 '語')⟩,
  ⟨``Owned.mapped, [v "banana é語"], v (Owned.mapped "banana é語")⟩,
  ⟨``Owned.join, [v "ab", v "語"], v (Owned.join "ab" "語")⟩,
  ⟨``Owned.mapped, [v ""], v (Owned.mapped "")⟩,
  ⟨``Owned.grow, [v ((#[1], 2) : Array Nat × Nat)], v (Owned.grow (#[1], 2))⟩,
  ⟨``Owned.unpacked, [v 3], v (Owned.unpacked 3)⟩,
  ⟨``Owned.unpacked, [v 0], v (Owned.unpacked 0)⟩,
  ⟨``Owned.eitherWay, [v 3], v (Owned.eitherWay 3)⟩,
  ⟨``Owned.growTwice, [v ((#[1], 2) : Array Nat × Nat)], v (Owned.growTwice (#[1], 2))⟩,
  ⟨``Owned.relisted, [v 7], v (Owned.relisted 7)⟩,
  ⟨``Owned.sieve, [v 60], v (Owned.sieve 60)⟩,
  ⟨``Owned.peeked, [v 9], v (Owned.peeked 9)⟩,
  ⟨``Owned.fromList, [v 7], v (Owned.fromList 7)⟩,
  ⟨``Owned.unwrapped, [v 5], v (Owned.unwrapped 5)⟩,
  ⟨``Owned.tableRow, [v 2], v (Owned.tableRow 2)⟩,
  ⟨``Owned.sortedBoth, [v (#[5, 3, 9, 1, 3, 0] : Array Nat)], v (Owned.sortedBoth #[5, 3, 9, 1, 3, 0])⟩,
  ⟨``Owned.rows, [v 3], v (Owned.rows 3)⟩
]

def internalSamples : List String := ["", "a", "abc", "  héllo wörld \n", "é", "aé🎉b", "日本語", "x1 y", " \n ", "é.é"]

def internalCases : List Case :=
  (internalSamples.flatMap fun s => ["", "a", "é", "  h"].flatMap fun t => [
    ⟨``Internals.strings, [v s, v t], v (Internals.strings s t)⟩,
    ⟨``Internals.numbers, [v s, v t], v (Internals.numbers s t)⟩,
    ⟨``Internals.flags, [v s, v t], v (Internals.flags s t)⟩]) ++ [
  ⟨``Internals.shown, [v (1.5 : Float), v (some 3), v [(some "a", (-2.0 : Float)), (none, (0.0 : Float))]], v (Internals.shown 1.5 (some 3) [(some "a", -2.0), (none, 0.0)])⟩,
  ⟨``Internals.shown, [v (-0.25 : Float), v (none : Option Nat), v ([] : List (Option String × Float))], v (Internals.shown (-0.25) none [])⟩]

def layoutCases : List Case :=
  ([0, 1, 2, 5, 8, 11].map fun n => ⟨``Layout.items, [v n], v (Layout.items n)⟩) ++
  ([0, 1, 40, 5000].map fun n => ⟨``Layout.long, [v n], v (Layout.long n)⟩) ++
  (["", "plain", "\\ #{x} \"é\" 語🎉'", String.ofList ((List.range 34).map Char.ofNat), "\x7f\u0080"].map fun s =>
    ⟨``Layout.quoted, [v s], v (Layout.quoted s)⟩) ++
  ([(0, 0), (9, -1), (127, 127), (128, -128), (2 ^ 63, -(2 ^ 63)), (2 ^ 64, 2 ^ 64), (10 ^ 40, -(10 ^ 40))].map fun (n, a) =>
    ⟨``Layout.decimal, [v n, v a], v (Layout.decimal n a)⟩)

def byteSamples : List (List Nat) := [[], [0], [1, 2, 3], [255, 0, 128, 65], [104, 195, 169], [195], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]

def byteCases : List Case :=
  (byteSamples.flatMap fun xs =>
    [⟨``Bytes.total, [v xs], v (Bytes.total xs)⟩, ⟨``Bytes.decode, [v xs], v (Bytes.decode xs)⟩] ++
    ([0, 2, 11, 12].map fun i => ⟨``Bytes.edit, [v xs, v i, v 300], v (Bytes.edit xs i 300)⟩) ++
    (byteSamples.map fun ys => ⟨``Bytes.order, [v xs, v ys], v (Bytes.order xs ys)⟩) ++
    ([[], [9, 8, 7, 6]].flatMap fun ys => [0, 1, 4, 20].flatMap fun so => [0, 2, 4, 9].flatMap fun d => [0, 1, 3, 50].map fun len =>
      ⟨``Bytes.slice, [v xs, v ys, v so, v d, v len], v (Bytes.slice xs ys so d len)⟩)) ++
  (["", "abc", "héllo", "日本語🎉"].map fun s => ⟨``Bytes.text, [v s], v (Bytes.text s)⟩) ++
  ([[237, 160, 128], [192, 128], [244, 144, 128, 128], [240, 159, 142, 137], [97, 255], [239, 187, 191, 97]].map fun xs =>
    ⟨``Bytes.decode, [v xs], v (Bytes.decode xs)⟩) ++
  ([[], [4], [1, 2, 3, 4, 5]].map fun xs => ⟨``Effects.stSum, [v xs], v (Effects.stSum xs)⟩) ++
  [⟨``Bytes.byteAt, [v [5, 6, 7], v 2], v (Bytes.byteAt [5, 6, 7] 2)⟩,
   ⟨``Bytes.edit, [v [1, 2], v (2 ^ 70), v 1], v (Bytes.edit [1, 2] (2 ^ 70) 1)⟩]

def signedSamples : List Int := [-129, -128, -1, 0, 1, 7, 9, 127, 128, -2147483648, 2147483647, 9223372036854775807, -9223372036854775808, 18446744073709551621]

def derivedCases : List Case :=
  ["{\"name\":\"a\",\"age\":3,\"tags\":[\"x\",\"y\"]}", "{\"name\":\"a\"}", "{\"age\":-1,\"name\":1,\"tags\":[]}", "[", "7"].map
    (fun s => ⟨``Derived.member, [v s], v (Derived.member s)⟩) ++
  ["{\"circle\":{\"r\":2}}", "{\"rect\":{\"w\":1,\"h\":2}}", "\"dot\"", "{\"blob\":1}", "\"circle\""].map
    (fun s => ⟨``Derived.figure, [v s], v (Derived.figure s)⟩)

def signedCases : List Case :=
  signedSamples.flatMap fun a => signedSamples.flatMap fun b => [
    ⟨``Signed.arith8, [v a, v b], v (Signed.arith8 a b)⟩,
    ⟨``Signed.facts8, [v a, v b, v (Float.ofInt b / 2)], v (Signed.facts8 a b (Float.ofInt b / 2))⟩,
    ⟨``Signed.arith16, [v a, v b], v (Signed.arith16 a b)⟩,
    ⟨``Signed.facts16, [v a, v b, v (Float.ofInt b / 2)], v (Signed.facts16 a b (Float.ofInt b / 2))⟩,
    ⟨``Signed.arith32, [v a, v b], v (Signed.arith32 a b)⟩,
    ⟨``Signed.facts32, [v a, v b, v (Float.ofInt b / 2)], v (Signed.facts32 a b (Float.ofInt b / 2))⟩,
    ⟨``Signed.arith64, [v a, v b], v (Signed.arith64 a b)⟩,
    ⟨``Signed.facts64, [v a, v b, v (Float.ofInt b / 2)], v (Signed.facts64 a b (Float.ofInt b / 2))⟩,
    ⟨``Signed.arithSize, [v a, v b], v (Signed.arithSize a b)⟩,
    ⟨``Signed.factsSize, [v a, v b, v (Float.ofInt b / 2)], v (Signed.factsSize a b (Float.ofInt b / 2))⟩]

def bitSamples : List (BitVec 8) := [0, 1, 2, 7, 100, 127, 128, 129, 200, 255]
def wideSamples : List (BitVec 128) := [0, 1, 3, 2 ^ 64, 2 ^ 127, (2 ^ 128 - 1 : Nat)]

def bitVecCases : List Case :=
  (bitSamples.flatMap fun a => bitSamples.flatMap fun b => [
    ⟨``BitVecs.arith8, [v a.toNat, v b.toNat], v (BitVecs.arith8 a b)⟩,
    ⟨``BitVecs.facts8, [v a.toNat, v b.toNat], v (BitVecs.facts8 a b)⟩]) ++
  (bitSamples.flatMap fun a => wideSamples.map fun b =>
    ⟨``BitVecs.widths, [v a.toNat, v b.toNat], v (BitVecs.widths a b)⟩) ++
  ([0, 5, 255, 256, 1000].flatMap fun n => ([-300, -1, 0, 127, 128] : List Int).map fun i =>
    ⟨``BitVecs.ofNats, [v n, v i], v (BitVecs.ofNats n i)⟩)

def signedFloatCases : List Case :=
  [0.0 / 0.0, 1.0 / 0.0, -1.0 / 0.0, 1e30, -1e30, 127.9, -128.9, -0.5].flatMap fun (f : Float) => [
    ⟨``Signed.facts8, [v (1 : Int), v (2 : Int), v f], v (Signed.facts8 1 2 f)⟩,
    ⟨``Signed.facts16, [v (1 : Int), v (2 : Int), v f], v (Signed.facts16 1 2 f)⟩,
    ⟨``Signed.facts32, [v (1 : Int), v (2 : Int), v f], v (Signed.facts32 1 2 f)⟩,
    ⟨``Signed.facts64, [v (1 : Int), v (2 : Int), v f], v (Signed.facts64 1 2 f)⟩,
    ⟨``Signed.factsSize, [v (1 : Int), v (2 : Int), v f], v (Signed.factsSize 1 2 f)⟩]

def thunkCases : List Case :=
  ([0, 1, 7, 2 ^ 70].flatMap fun n => [
    ⟨``Thunks.twice, [v n], v (Thunks.twice n)⟩,
    ⟨``Thunks.pure, [v n], v (Thunks.pure n)⟩,
    ⟨``Thunks.mapped, [v n], v (Thunks.mapped n)⟩,
    ⟨``Thunks.bound, [v n], v (Thunks.bound n)⟩]) ++ [
  ⟨``Thunks.stream, [v 0], v (Thunks.stream 0)⟩,
  ⟨``Thunks.stream, [v 5], v (Thunks.stream 5)⟩,
  ⟨``Thunks.shared, [v (#[] : Array Nat)], v (Thunks.shared #[])⟩,
  ⟨``Thunks.shared, [v #[7, 8]], v (Thunks.shared #[7, 8])⟩,
  ⟨``Thunks.text, [v ""], v (Thunks.text "")⟩,
  ⟨``Thunks.text, [v "héllo"], v (Thunks.text "héllo")⟩]

def floatSamples : List Float := [0.0, -0.0, 1.5, -2.25, 0.3, 1e21, 5e-324, 1e-7, 2.5, -2.5, 300.7, -3.0, 1e308, 1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0, 123456789.123456789]

def taskCases : List Case :=
  ([0, 1, 7, 2 ^ 70].flatMap fun n => [
    ⟨``Tasks.chain, [v n], v (Tasks.chain n)⟩,
    ⟨``Tasks.parSum, [v [n, 2, n]], v (Tasks.parSum [n, 2, n])⟩,
    ⟨``Tasks.shared, [v #[n, 3]], v (Tasks.shared #[n, 3])⟩]) ++ [
  ⟨``Tasks.parSum, [v ([] : List Nat)], v (Tasks.parSum [])⟩,
  ⟨``Tasks.shared, [v (#[] : Array Nat)], v (Tasks.shared #[])⟩]

-- Not in floatSamples: these sit just below or above a rounding tie at six decimals, where Ruby's `format("%f")` was off by one.
def nearTies : List Float := [Float.ofBits 13814032910349792004, 6146.4354945000005, 0.0078125, -0.0234375, 0.5000005]

def floatCases : List Case :=
  (nearTies.map fun a => ⟨``Floats.show_, [v a], v (Floats.show_ a)⟩) ++
  floatSamples.flatMap (fun a => [
    ⟨``Floats.show_, [v a], v (Floats.show_ a)⟩,
    ⟨``Floats.literal, [v a], v (Floats.literal a)⟩,
    ⟨``Floats.toU8, [v a], v (Floats.toU8 a)⟩,
    ⟨``Floats.toU64, [v a], v (Floats.toU64 a)⟩,
    ⟨``Floats.toSize, [v a], v (Floats.toSize a)⟩,
    ⟨``Floats.classify, [v a], v (Floats.classify a)⟩,
    ⟨``Floats.bits, [v a], v (Floats.bits a)⟩,
    ⟨``Floats.split, [v a], v (Floats.split a)⟩,
    ⟨``Floats.roots, [v a], v (Floats.roots a)⟩,
    ⟨``Floats.whole, [v a], v (Floats.whole a)⟩,
    ⟨``Floats.inverse, [v a], v (Floats.inverse a)⟩,
    ⟨``Floats.scale, [v a, v (3 : Int)], v (Floats.scale a 3)⟩,
    ⟨``Floats.scale, [v a, v (-100000 : Int)], v (Floats.scale a (-100000))⟩,
    ⟨``Floats.scale, [v a, v (100000 : Int)], v (Floats.scale a 100000)⟩]) ++
  (floatSamples.flatMap fun a => floatSamples.flatMap fun b => [
    ⟨``Floats.arith, [v a, v b], v (Floats.arith a b)⟩,
    ⟨``Floats.lt, [v a, v b], v (Floats.lt a b)⟩,
    ⟨``Floats.le, [v a, v b], v (Floats.le a b)⟩,
    ⟨``Floats.eq, [v a, v b], v (Floats.eq a b)⟩,
    ⟨``Floats.maxOf, [v a, v b], v (Floats.maxOf a b)⟩]) ++ [
  ⟨``Floats.ofNat, [v 0], v (Floats.ofNat 0)⟩,
  ⟨``Floats.ofNat, [v 7], v (Floats.ofNat 7)⟩,
  ⟨``Floats.ofNat, [v (2 ^ 53 + 1)], v (Floats.ofNat (2 ^ 53 + 1))⟩,
  ⟨``Floats.ofNat, [v (10 ^ 400)], v (Floats.ofNat (10 ^ 400))⟩,
  ⟨``Floats.ofInt, [v (-7 : Int)], v (Floats.ofInt (-7))⟩,
  ⟨``Floats.ofInt, [v (-(10 : Int) ^ 30)], v (Floats.ofInt (-(10 : Int) ^ 30))⟩,
  ⟨``Floats.ofU8, [v (255 : UInt8)], v (Floats.ofU8 255)⟩,
  ⟨``Floats.ofU64, [v (18446744073709551615 : UInt64)], v (Floats.ofU64 18446744073709551615)⟩,
  ⟨``Floats.ofBits, [v (4609434218613702656 : UInt64)], v (Floats.ofBits 4609434218613702656)⟩,
  ⟨``Floats.mean, [v (#[1.5, 2.5, 5.0] : Array Float)], v (Floats.mean #[1.5, 2.5, 5.0])⟩,
  ⟨``Floats.mean, [v (#[] : Array Float)], v (Floats.mean #[])⟩,
  ⟨``Floats.packedScale, [v (#[1.5, -2.0] : Array Float), v (2.0 : Float)], v (Floats.packedScale #[1.5, -2.0] 2.0)⟩,
  ⟨``Floats.packedScale, [v (#[] : Array Float), v (3.0 : Float)], v (Floats.packedScale #[] 3.0)⟩]

def singleSamples : List Float :=
  [0.0, -0.0, 1.5, -2.25, 0.3, 1e21, 1e-45, 1e-40, 3.4e38, 3.4028235e38, 3.402823567797336e38, 3.4028235677973366e38, 1e39, 300.7, -3.0, 16777217.0,
   2.5, 0.5, 1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0]

def fusedSamples : List Float := [0.1, -3.0, 1.000244140625, 1e-30, 3e38, 1.401298464324817e-45, -0.0, 1.0 / 0.0, 0.0 / 0.0]

def singleCases : List Case :=
  singleSamples.flatMap (fun a => [
    ⟨``Singles.show_, [v a], v (Singles.show_ a)⟩,
    ⟨``Singles.bits, [v a], v (Singles.bits a)⟩,
    ⟨``Singles.classify, [v a], v (Singles.classify a)⟩,
    ⟨``Singles.toUInts, [v a], v (Singles.toUInts a)⟩,
    ⟨``Singles.toInts, [v a], v (Singles.toInts a)⟩,
    ⟨``Singles.literal, [v a], v (Singles.literal a)⟩,
    ⟨``Singles.split, [v a], v (Singles.split a)⟩,
    ⟨``Singles.whole, [v a], v (Singles.whole a)⟩,
    ⟨``Singles.scale, [v a, v (3 : Int)], v (Singles.scale a 3)⟩,
    ⟨``Singles.scale, [v a, v (-160 : Int)], v (Singles.scale a (-160))⟩,
    ⟨``Singles.scale, [v a, v (100000 : Int)], v (Singles.scale a 100000)⟩]) ++
  ((floatSamples ++ singleSamples).flatMap fun a => [2 ^ 31 - 1, 2 ^ 31, -(2 ^ 31), -(2 ^ 31) - 1, 2 ^ 40, -(2 ^ 40)].flatMap fun (e : Int) => [
    ⟨``Floats.scale, [v a, v e], v (Floats.scale a e)⟩,
    ⟨``Singles.scale, [v a, v e], v (Singles.scale a e)⟩]) ++
  (singleSamples.flatMap fun a => singleSamples.flatMap fun b => [
    ⟨``Singles.arith, [v a, v b], v (Singles.arith a b)⟩,
    ⟨``Singles.cmp, [v a, v b], v (Singles.cmp a b)⟩,
    ⟨``Singles.pick, [v a, v b], v (Singles.pick a b)⟩]) ++
  (fusedSamples.flatMap fun a => fusedSamples.flatMap fun b => fusedSamples.map fun c =>
    ⟨``Singles.fused, [v a, v b, v c], v (Singles.fused a b c)⟩) ++
  ([0, 1, 255, 16777217, 2 ^ 31 + 1, 2 ^ 63 + 2 ^ 39 + 1, 2 ^ 64 - 1, 2 ^ 70 + 1].map fun n =>
    ⟨``Singles.ofInts, [v n], v (Singles.ofInts n)⟩) ++
  ([0, 1, 0x7f800000, 0xff800000, 0x7fc00001, 0x00000001, 0x80000000].map fun (u : UInt32) =>
    ⟨``Singles.ofBits, [v u], v (Singles.ofBits u)⟩)

def linearCases : List Case := [
  ⟨``Linear.pick, [v 0, v ([(1, 2), (5, 3), (4, 4)] : List (Nat × Nat))], v (Linear.pick 0 [(1, 2), (5, 3), (4, 4)])⟩,
  ⟨``Linear.pairUp, [v ([1, 1, 2, 3, 3, 3] : List Nat)], v (Linear.pairUp [1, 1, 2, 3, 3, 3])⟩,
  ⟨``Linear.bushSort, [v ([3, 9, 1, 7, 5, 2] : List Nat)], v (Linear.bushSort [3, 9, 1, 7, 5, 2])⟩,
  ⟨``Linear.roseSum, [v 70, v 5], v (Linear.roseSum 70 5)⟩,
  ⟨``Linear.wide, [v 3, v (List.replicate 100 7)], v (Linear.wide 3 (List.replicate 100 7))⟩,
  ⟨``Linear.large, [v ([1, 2, 3, 4] : List Nat)], v (Linear.large [1, 2, 3, 4])⟩,
  ⟨``Linear.twice, [v ([] : List Nat)], v (Linear.twice [])⟩,
  ⟨``Linear.keep, [v ([] : List Nat)], v (Linear.keep [])⟩,
  ⟨``Linear.scan, [v 0, v ([] : List Nat)], v (Linear.scan 0 [])⟩,
  ⟨``Linear.scan, [v 3, v ([] : List Nat)], v (Linear.scan 3 [])⟩,
  ⟨``Linear.scan, [v 10, v ([] : List Nat)], v (Linear.scan 10 [])⟩,
  ⟨``Linear.twice, [v ([7] : List Nat)], v (Linear.twice [7])⟩,
  ⟨``Linear.keep, [v ([7] : List Nat)], v (Linear.keep [7])⟩,
  ⟨``Linear.scan, [v 0, v ([7] : List Nat)], v (Linear.scan 0 [7])⟩,
  ⟨``Linear.scan, [v 3, v ([7] : List Nat)], v (Linear.scan 3 [7])⟩,
  ⟨``Linear.scan, [v 10, v ([7] : List Nat)], v (Linear.scan 10 [7])⟩,
  ⟨``Linear.twice, [v ([1, 2] : List Nat)], v (Linear.twice [1, 2])⟩,
  ⟨``Linear.keep, [v ([1, 2] : List Nat)], v (Linear.keep [1, 2])⟩,
  ⟨``Linear.scan, [v 0, v ([1, 2] : List Nat)], v (Linear.scan 0 [1, 2])⟩,
  ⟨``Linear.scan, [v 3, v ([1, 2] : List Nat)], v (Linear.scan 3 [1, 2])⟩,
  ⟨``Linear.scan, [v 10, v ([1, 2] : List Nat)], v (Linear.scan 10 [1, 2])⟩,
  ⟨``Linear.twice, [v ([4, 2, 9, 7, 3, 8] : List Nat)], v (Linear.twice [4, 2, 9, 7, 3, 8])⟩,
  ⟨``Linear.keep, [v ([4, 2, 9, 7, 3, 8] : List Nat)], v (Linear.keep [4, 2, 9, 7, 3, 8])⟩,
  ⟨``Linear.scan, [v 0, v ([4, 2, 9, 7, 3, 8] : List Nat)], v (Linear.scan 0 [4, 2, 9, 7, 3, 8])⟩,
  ⟨``Linear.scan, [v 3, v ([4, 2, 9, 7, 3, 8] : List Nat)], v (Linear.scan 3 [4, 2, 9, 7, 3, 8])⟩,
  ⟨``Linear.scan, [v 10, v ([4, 2, 9, 7, 3, 8] : List Nat)], v (Linear.scan 10 [4, 2, 9, 7, 3, 8])⟩,
  ⟨``Linear.twice, [v ([2, 4, 6, huge] : List Nat)], v (Linear.twice [2, 4, 6, huge])⟩,
  ⟨``Linear.keep, [v ([2, 4, 6, huge] : List Nat)], v (Linear.keep [2, 4, 6, huge])⟩,
  ⟨``Linear.scan, [v 0, v ([2, 4, 6, huge] : List Nat)], v (Linear.scan 0 [2, 4, 6, huge])⟩,
  ⟨``Linear.scan, [v 3, v ([2, 4, 6, huge] : List Nat)], v (Linear.scan 3 [2, 4, 6, huge])⟩,
  ⟨``Linear.scan, [v 10, v ([2, 4, 6, huge] : List Nat)], v (Linear.scan 10 [2, 4, 6, huge])⟩,
  ⟨``Linear.merge, [v ([] : List Nat), v ([1] : List Nat)], v (Linear.merge [] [1])⟩,
  ⟨``Linear.merge, [v ([1, 3, 5] : List Nat), v ([2, 4, 6, 8] : List Nat)], v (Linear.merge [1, 3, 5] [2, 4, 6, 8])⟩,
  ⟨``Linear.merge, [v ([1, 1, 2] : List Nat), v ([1, 2, 2] : List Nat)], v (Linear.merge [1, 1, 2] [1, 2, 2])⟩,
  ⟨``Linear.merge, [v ([5] : List Nat), v ([] : List Nat)], v (Linear.merge [5] [])⟩,
  ⟨``Linear.tally, [v 0], v (Linear.tally 0)⟩,
  ⟨``Linear.tally, [v 1], v (Linear.tally 1)⟩,
  ⟨``Linear.tally, [v 2], v (Linear.tally 2)⟩,
  ⟨``Linear.tally, [v 9], v (Linear.tally 9)⟩,
  ⟨``Linear.tally, [v 200], v (Linear.tally 200)⟩,
  ⟨``Linear.book, [v ([[[1, 2], [3]], [], [[4], []]] : List (List (List Nat)))], v (Linear.book [[[1, 2], [3]], [], [[4], []]])⟩
]

def ratSamples : List Rat := [0, 1 / 3, -5 / 6, -7 / 2, 4, -3, 12345678901234567890123 / 98765432109876543210]

def ratCases : List Case :=
  [((6 : Int), 4), (-6, 4), (5, 0), (0, 7)].map (fun (n, d) => ⟨``Ratios.reduced, [v n, v d], v (Ratios.reduced n d)⟩) ++
  ratSamples.flatMap fun a =>
    [⟨``Ratios.parts, [v a], v (Ratios.parts a)⟩, ⟨``Ratios.text, [v a], v (Ratios.text a)⟩] ++
    ratSamples.flatMap fun b =>
      [⟨``Ratios.arith, [v a, v b], v (Ratios.arith a b)⟩, ⟨``Ratios.compare, [v a, v b], v (Ratios.compare a b)⟩]

def dateCases : List Case :=
  [0, 1, -1, 59, 20450, 11016, -141428, -719529, 3000000].map (fun (n : Int) => ⟨``Dates.onDay, [v n], v (Dates.onDay n)⟩) ++
  [0, 1, -1, 999999999, -1000000001, 1767225600123456789].map fun (n : Int) => ⟨``Dates.clock, [v n], v (Dates.clock n)⟩

def bucketCases : List Case :=
  [0, 5, 0x3fffffffffffffff, 0x4000000000000000, 0x9e3779b97f4a7c15, 0xffffffffffffffff].flatMap fun (h : UInt64) =>
    [0, 7, 0xffffffff, 0x1ffffffff, 0xffffffffffffffff].flatMap fun (m : USize) => [
      ⟨``Maps.bucket, [v h, v m], v (Maps.bucket h m)⟩,
      ⟨``Maps.bucketSteps, [v h, v m], v (Maps.bucketSteps h m)⟩,
      ⟨``Maps.notBucket, [v h, v m], v (Maps.notBucket h m)⟩]

def mapCases : List Case := [
  ⟨``Maps.distinct, [v ([] : List Nat)], v (Maps.distinct ([] : List Nat))⟩,
  ⟨``Maps.groupBy, [v 23, v ((List.range 60).map (· * 7))], v (Maps.groupBy 23 ((List.range 60).map (· * 7)))⟩,
  ⟨``Maps.groupBy, [v 40, v ((List.range 90).map (· * 39))], v (Maps.groupBy 40 ((List.range 90).map (· * 39)))⟩,
  ⟨``Maps.squares, [v ([] : List Nat)], v (Maps.squares ([] : List Nat))⟩,
  ⟨``Maps.lookup, [v ([] : List Nat), v 0], v (Maps.lookup ([] : List Nat) 0)⟩,
  ⟨``Maps.without, [v ([] : List Nat), v 0], v (Maps.without ([] : List Nat) 0)⟩,
  ⟨``Maps.lookup, [v ([] : List Nat), v 3], v (Maps.lookup ([] : List Nat) 3)⟩,
  ⟨``Maps.without, [v ([] : List Nat), v 3], v (Maps.without ([] : List Nat) 3)⟩,
  ⟨``Maps.lookup, [v ([] : List Nat), v huge], v (Maps.lookup ([] : List Nat) huge)⟩,
  ⟨``Maps.without, [v ([] : List Nat), v huge], v (Maps.without ([] : List Nat) huge)⟩,
  ⟨``Maps.distinct, [v [1, 2, 2, 3, 3, 3]], v (Maps.distinct [1, 2, 2, 3, 3, 3])⟩,
  ⟨``Maps.squares, [v [1, 2, 2, 3, 3, 3]], v (Maps.squares [1, 2, 2, 3, 3, 3])⟩,
  ⟨``Maps.lookup, [v [1, 2, 2, 3, 3, 3], v 0], v (Maps.lookup [1, 2, 2, 3, 3, 3] 0)⟩,
  ⟨``Maps.without, [v [1, 2, 2, 3, 3, 3], v 0], v (Maps.without [1, 2, 2, 3, 3, 3] 0)⟩,
  ⟨``Maps.lookup, [v [1, 2, 2, 3, 3, 3], v 3], v (Maps.lookup [1, 2, 2, 3, 3, 3] 3)⟩,
  ⟨``Maps.without, [v [1, 2, 2, 3, 3, 3], v 3], v (Maps.without [1, 2, 2, 3, 3, 3] 3)⟩,
  ⟨``Maps.lookup, [v [1, 2, 2, 3, 3, 3], v huge], v (Maps.lookup [1, 2, 2, 3, 3, 3] huge)⟩,
  ⟨``Maps.without, [v [1, 2, 2, 3, 3, 3], v huge], v (Maps.without [1, 2, 2, 3, 3, 3] huge)⟩,
  ⟨``Maps.distinct, [v [5, 1000, 17, 64, 128, 5]], v (Maps.distinct [5, 1000, 17, 64, 128, 5])⟩,
  ⟨``Maps.squares, [v [5, 1000, 17, 64, 128, 5]], v (Maps.squares [5, 1000, 17, 64, 128, 5])⟩,
  ⟨``Maps.lookup, [v [5, 1000, 17, 64, 128, 5], v 0], v (Maps.lookup [5, 1000, 17, 64, 128, 5] 0)⟩,
  ⟨``Maps.without, [v [5, 1000, 17, 64, 128, 5], v 0], v (Maps.without [5, 1000, 17, 64, 128, 5] 0)⟩,
  ⟨``Maps.lookup, [v [5, 1000, 17, 64, 128, 5], v 3], v (Maps.lookup [5, 1000, 17, 64, 128, 5] 3)⟩,
  ⟨``Maps.without, [v [5, 1000, 17, 64, 128, 5], v 3], v (Maps.without [5, 1000, 17, 64, 128, 5] 3)⟩,
  ⟨``Maps.lookup, [v [5, 1000, 17, 64, 128, 5], v huge], v (Maps.lookup [5, 1000, 17, 64, 128, 5] huge)⟩,
  ⟨``Maps.without, [v [5, 1000, 17, 64, 128, 5], v huge], v (Maps.without [5, 1000, 17, 64, 128, 5] huge)⟩,
  ⟨``Maps.distinct, [v (List.range 100)], v (Maps.distinct (List.range 100))⟩,
  ⟨``Maps.squares, [v (List.range 100)], v (Maps.squares (List.range 100))⟩,
  ⟨``Maps.lookup, [v (List.range 100), v 0], v (Maps.lookup (List.range 100) 0)⟩,
  ⟨``Maps.without, [v (List.range 100), v 0], v (Maps.without (List.range 100) 0)⟩,
  ⟨``Maps.lookup, [v (List.range 100), v 3], v (Maps.lookup (List.range 100) 3)⟩,
  ⟨``Maps.without, [v (List.range 100), v 3], v (Maps.without (List.range 100) 3)⟩,
  ⟨``Maps.lookup, [v (List.range 100), v huge], v (Maps.lookup (List.range 100) huge)⟩,
  ⟨``Maps.without, [v (List.range 100), v huge], v (Maps.without (List.range 100) huge)⟩,
  ⟨``Maps.distinct, [v [huge, 0, huge]], v (Maps.distinct [huge, 0, huge])⟩,
  ⟨``Maps.squares, [v [huge, 0, huge]], v (Maps.squares [huge, 0, huge])⟩,
  ⟨``Maps.lookup, [v [huge, 0, huge], v 0], v (Maps.lookup [huge, 0, huge] 0)⟩,
  ⟨``Maps.without, [v [huge, 0, huge], v 0], v (Maps.without [huge, 0, huge] 0)⟩,
  ⟨``Maps.lookup, [v [huge, 0, huge], v 3], v (Maps.lookup [huge, 0, huge] 3)⟩,
  ⟨``Maps.without, [v [huge, 0, huge], v 3], v (Maps.without [huge, 0, huge] 3)⟩,
  ⟨``Maps.lookup, [v [huge, 0, huge], v huge], v (Maps.lookup [huge, 0, huge] huge)⟩,
  ⟨``Maps.without, [v [huge, 0, huge], v huge], v (Maps.without [huge, 0, huge] huge)⟩,
  ⟨``Maps.freq, [v ([] : List String)], v (Maps.freq ([] : List String))⟩,
  ⟨``Maps.member, [v ([] : List String), v "a"], v (Maps.member ([] : List String) "a")⟩,
  ⟨``Maps.member, [v ([] : List String), v "語"], v (Maps.member ([] : List String) "語")⟩,
  ⟨``Maps.member, [v ([] : List String), v ""], v (Maps.member ([] : List String) "")⟩,
  ⟨``Maps.freq, [v ["a", "b", "a"]], v (Maps.freq ["a", "b", "a"])⟩,
  ⟨``Maps.member, [v ["a", "b", "a"], v "a"], v (Maps.member ["a", "b", "a"] "a")⟩,
  ⟨``Maps.member, [v ["a", "b", "a"], v "語"], v (Maps.member ["a", "b", "a"] "語")⟩,
  ⟨``Maps.member, [v ["a", "b", "a"], v ""], v (Maps.member ["a", "b", "a"] "")⟩,
  ⟨``Maps.freq, [v ["日本", "語", "日本", "", "a longer key than eight bytes"]], v (Maps.freq ["日本", "語", "日本", "", "a longer key than eight bytes"])⟩,
  ⟨``Maps.member, [v ["日本", "語", "日本", "", "a longer key than eight bytes"], v "a"], v (Maps.member ["日本", "語", "日本", "", "a longer key than eight bytes"] "a")⟩,
  ⟨``Maps.member, [v ["日本", "語", "日本", "", "a longer key than eight bytes"], v "語"], v (Maps.member ["日本", "語", "日本", "", "a longer key than eight bytes"] "語")⟩,
  ⟨``Maps.member, [v ["日本", "語", "日本", "", "a longer key than eight bytes"], v ""], v (Maps.member ["日本", "語", "日本", "", "a longer key than eight bytes"] "")⟩,
  ⟨``Maps.upTo, [v 0], v (Maps.upTo 0)⟩,
  ⟨``Maps.upTo, [v 1], v (Maps.upTo 1)⟩,
  ⟨``Maps.upTo, [v 9], v (Maps.upTo 9)⟩,
  ⟨``Maps.upTo, [v 200], v (Maps.upTo 200)⟩,
  ⟨``Maps.hashNat, [v 0], v (Maps.hashNat 0)⟩,
  ⟨``Maps.hashNat, [v 1], v (Maps.hashNat 1)⟩,
  ⟨``Maps.hashNat, [v (2^64 - 1)], v (Maps.hashNat (2^64 - 1))⟩,
  ⟨``Maps.hashNat, [v (2^64)], v (Maps.hashNat (2^64))⟩,
  ⟨``Maps.hashNat, [v huge], v (Maps.hashNat huge)⟩,
  ⟨``Maps.hashInt, [v (0 : Int)], v (Maps.hashInt (0 : Int))⟩,
  ⟨``Maps.hashInt, [v (-1 : Int)], v (Maps.hashInt (-1 : Int))⟩,
  ⟨``Maps.hashInt, [v (5 : Int)], v (Maps.hashInt (5 : Int))⟩,
  ⟨``Maps.hashInt, [v hugeInt], v (Maps.hashInt hugeInt)⟩,
  ⟨``Maps.hashInt, [v (-hugeInt)], v (Maps.hashInt (-hugeInt))⟩,
  ⟨``Maps.hashString, [v ""], v (Maps.hashString "")⟩,
  ⟨``Maps.hashPair, [v 7, v ""], v (Maps.hashPair 7 "")⟩,
  ⟨``Maps.hashString, [v "a"], v (Maps.hashString "a")⟩,
  ⟨``Maps.hashPair, [v 7, v "a"], v (Maps.hashPair 7 "a")⟩,
  ⟨``Maps.hashString, [v "abcdefg"], v (Maps.hashString "abcdefg")⟩,
  ⟨``Maps.hashPair, [v 7, v "abcdefg"], v (Maps.hashPair 7 "abcdefg")⟩,
  ⟨``Maps.hashString, [v "abcdefgh"], v (Maps.hashString "abcdefgh")⟩,
  ⟨``Maps.hashPair, [v 7, v "abcdefgh"], v (Maps.hashPair 7 "abcdefgh")⟩,
  ⟨``Maps.hashString, [v "abcdefghi"], v (Maps.hashString "abcdefghi")⟩,
  ⟨``Maps.hashPair, [v 7, v "abcdefghi"], v (Maps.hashPair 7 "abcdefghi")⟩,
  ⟨``Maps.hashString, [v "日本語のテキスト"], v (Maps.hashString "日本語のテキスト")⟩,
  ⟨``Maps.hashPair, [v 7, v "日本語のテキスト"], v (Maps.hashPair 7 "日本語のテキスト")⟩,
  ⟨``Maps.hashString, [v "a🎉b"], v (Maps.hashString "a🎉b")⟩,
  ⟨``Maps.hashPair, [v 7, v "a🎉b"], v (Maps.hashPair 7 "a🎉b")⟩,
  ⟨``Maps.hashString, [v "0123456789abcdef0123456789"], v (Maps.hashString "0123456789abcdef0123456789")⟩,
  ⟨``Maps.hashPair, [v 7, v "0123456789abcdef0123456789"], v (Maps.hashPair 7 "0123456789abcdef0123456789")⟩,
  ⟨``Maps.hashList, [v ([] : List Nat)], v (Maps.hashList ([] : List Nat))⟩,
  ⟨``Maps.hashList, [v [1, 2, 2, 3, 3, 3]], v (Maps.hashList [1, 2, 2, 3, 3, 3])⟩,
  ⟨``Maps.hashList, [v [5, 1000, 17, 64, 128, 5]], v (Maps.hashList [5, 1000, 17, 64, 128, 5])⟩,
  ⟨``Maps.hashList, [v (List.range 100)], v (Maps.hashList (List.range 100))⟩,
  ⟨``Maps.hashList, [v [huge, 0, huge]], v (Maps.hashList [huge, 0, huge])⟩,
  ⟨``Maps.hashMisc, [v true, v 'é', v (none : Option Nat)], v (Maps.hashMisc true 'é' (none : Option Nat))⟩,
  ⟨``Maps.hashMisc, [v true, v 'é', v (some 3)], v (Maps.hashMisc true 'é' (some 3))⟩,
  ⟨``Maps.hashMisc, [v false, v 'é', v (none : Option Nat)], v (Maps.hashMisc false 'é' (none : Option Nat))⟩,
  ⟨``Maps.hashMisc, [v false, v 'é', v (some 3)], v (Maps.hashMisc false 'é' (some 3))⟩
]

def cases : List Case := [
  ⟨``Strings.showNat, [v 0], v (Strings.showNat 0)⟩,
  ⟨``Strings.showNat, [v 7], v (Strings.showNat 7)⟩,
  ⟨``Strings.showNat, [v 1234567890], v (Strings.showNat 1234567890)⟩,
  ⟨``Strings.showNat, [v huge], v (Strings.showNat huge)⟩,
  ⟨``Strings.showInt, [v (0 : Int)], v (Strings.showInt (0))⟩,
  ⟨``Strings.showInt, [v (-7 : Int)], v (Strings.showInt (-7))⟩,
  ⟨``Strings.showInt, [v (hugeInt : Int)], v (Strings.showInt (hugeInt))⟩,
  ⟨``Strings.showInt, [v (-hugeInt : Int)], v (Strings.showInt (-hugeInt))⟩,
  ⟨``Strings.describe, [v "x", v 3, v true], v (Strings.describe "x" 3 true)⟩,
  ⟨``Strings.describe, [v "日本", v 0, v false], v (Strings.describe "日本" 0 false)⟩,
  ⟨``Strings.showList, [v ([] : List Nat)], v (Strings.showList [])⟩,
  ⟨``Strings.showList, [v ([1, 22, 333] : List Nat)], v (Strings.showList [1, 22, 333])⟩,
  ⟨``Strings.showU8, [v (0 : UInt8)], v (Strings.showU8 0)⟩,
  ⟨``Strings.showU8, [v (255 : UInt8)], v (Strings.showU8 255)⟩,
  ⟨``Strings.firstOf, [v [4, 5]], v (Strings.firstOf [4, 5])⟩,
  ⟨``Strings.checked, [v 3], v (Strings.checked 3)⟩,
  ⟨``Strings.spec_price, [v 3], v (Strings.spec_price 3)⟩,
  ⟨``Strings.spec_1, [v 3], v (Strings.spec_1 3)⟩,
  ⟨``Strings._lam_1, [v 3], v (Strings._lam_1 3)⟩,
  ⟨``Strings._at_.limit, [v 3], v (Strings._at_.limit 3)⟩,
  ⟨``Strings.dotted, [v 3], v (Strings.dotted 3)⟩,
  ⟨``Strings.useTwice, [v 3], v (Strings.useTwice 3)⟩,
  ⟨``Strings._at_.spec_1, [v 3], v (Strings._at_.spec_1 3)⟩,
  ⟨``Strings._at_.Nat.add.spec_1, [v 3], v (Strings._at_.Nat.add.spec_1 3)⟩,
  ⟨``Strings.greet, [v ""], v (Strings.greet "")⟩,
  ⟨``Strings.greet, [v "a"], v (Strings.greet "a")⟩,
  ⟨``Strings.greet, [v "abc"], v (Strings.greet "abc")⟩,
  ⟨``Strings.greet, [v "日本語"], v (Strings.greet "日本語")⟩,
  ⟨``Strings.greet, [v "a🎉b"], v (Strings.greet "a🎉b")⟩,
  ⟨``Strings.greet, [v "line\nbreak \"q\" \\"], v (Strings.greet "line\nbreak \"q\" \\")⟩,
  ⟨``Strings.len, [v ""], v (Strings.len "")⟩,
  ⟨``Strings.len, [v "a"], v (Strings.len "a")⟩,
  ⟨``Strings.len, [v "abc"], v (Strings.len "abc")⟩,
  ⟨``Strings.len, [v "日本語"], v (Strings.len "日本語")⟩,
  ⟨``Strings.len, [v "a🎉b"], v (Strings.len "a🎉b")⟩,
  ⟨``Strings.len, [v "line\nbreak \"q\" \\"], v (Strings.len "line\nbreak \"q\" \\")⟩,
  ⟨``Strings.bytes, [v ""], v (Strings.bytes "")⟩,
  ⟨``Strings.bytes, [v "a"], v (Strings.bytes "a")⟩,
  ⟨``Strings.bytes, [v "abc"], v (Strings.bytes "abc")⟩,
  ⟨``Strings.bytes, [v "日本語"], v (Strings.bytes "日本語")⟩,
  ⟨``Strings.bytes, [v "a🎉b"], v (Strings.bytes "a🎉b")⟩,
  ⟨``Strings.bytes, [v "line\nbreak \"q\" \\"], v (Strings.bytes "line\nbreak \"q\" \\")⟩,
  ⟨``Strings.isEmpty, [v ""], v (Strings.isEmpty "")⟩,
  ⟨``Strings.isEmpty, [v "a"], v (Strings.isEmpty "a")⟩,
  ⟨``Strings.isEmpty, [v "abc"], v (Strings.isEmpty "abc")⟩,
  ⟨``Strings.isEmpty, [v "日本語"], v (Strings.isEmpty "日本語")⟩,
  ⟨``Strings.isEmpty, [v "a🎉b"], v (Strings.isEmpty "a🎉b")⟩,
  ⟨``Strings.isEmpty, [v "line\nbreak \"q\" \\"], v (Strings.isEmpty "line\nbreak \"q\" \\")⟩,
  ⟨``Strings.eq, [v "", v ""], v (Strings.eq "" "")⟩,
  ⟨``Strings.eq, [v "a", v "b"], v (Strings.eq "a" "b")⟩,
  ⟨``Strings.eq, [v "b", v "a"], v (Strings.eq "b" "a")⟩,
  ⟨``Strings.eq, [v "abc", v "abd"], v (Strings.eq "abc" "abd")⟩,
  ⟨``Strings.eq, [v "ab", v "abc"], v (Strings.eq "ab" "abc")⟩,
  ⟨``Strings.eq, [v "é", v "z"], v (Strings.eq "é" "z")⟩,
  ⟨``Strings.eq, [v "日本", v "🎉"], v (Strings.eq "日本" "🎉")⟩,
  ⟨``Strings.eq, [v "🎉", v "￮"], v (Strings.eq "🎉" "￮")⟩,
  ⟨``Strings.eq, [v "same", v "same"], v (Strings.eq "same" "same")⟩,
  ⟨``Strings.lt, [v "", v ""], v (Strings.lt "" "")⟩,
  ⟨``Strings.lt, [v "a", v "b"], v (Strings.lt "a" "b")⟩,
  ⟨``Strings.lt, [v "b", v "a"], v (Strings.lt "b" "a")⟩,
  ⟨``Strings.lt, [v "abc", v "abd"], v (Strings.lt "abc" "abd")⟩,
  ⟨``Strings.lt, [v "ab", v "abc"], v (Strings.lt "ab" "abc")⟩,
  ⟨``Strings.lt, [v "é", v "z"], v (Strings.lt "é" "z")⟩,
  ⟨``Strings.lt, [v "日本", v "🎉"], v (Strings.lt "日本" "🎉")⟩,
  ⟨``Strings.lt, [v "🎉", v "￮"], v (Strings.lt "🎉" "￮")⟩,
  ⟨``Strings.lt, [v "same", v "same"], v (Strings.lt "same" "same")⟩,
  ⟨``Strings.exclaim, [v "", v 'a'], v (Strings.exclaim "" 'a')⟩,
  ⟨``Strings.exclaim, [v "ab", v '語'], v (Strings.exclaim "ab" '語')⟩,
  ⟨``Strings.exclaim, [v "x", v '🎉'], v (Strings.exclaim "x" '🎉')⟩,
  ⟨``Strings.numbered, [v 12, v 'é'], v (Strings.numbered 12 'é')⟩,
  ⟨``Strings.numbered, [v 7, v '🎉'], v (Strings.numbered 7 '🎉')⟩,
  ⟨``Strings.numbered, [v 99, v 'a'], v (Strings.numbered 99 'a')⟩,
  ⟨``Strings.ofChars, [v ([] : List Char)], v (Strings.ofChars [])⟩,
  ⟨``Strings.ofChars, [v (['a', '語', '🎉'] : List Char)], v (Strings.ofChars ['a', '語', '🎉'])⟩,
  ⟨``Strings.quoted, [], v Strings.quoted⟩,
  ⟨``Strings.repeated, [v "ab", v 0], v (Strings.repeated "ab" 0)⟩,
  ⟨``Strings.repeated, [v "ab", v 3], v (Strings.repeated "ab" 3)⟩,
  ⟨``Strings.repeated, [v "語", v 4], v (Strings.repeated "語" 4)⟩,
  ⟨``Strings.pick, [v true], v (Strings.pick true)⟩,
  ⟨``Strings.pick, [v false], v (Strings.pick false)⟩,
  ⟨``Strings.initial, [v 'a'], v (Strings.initial 'a')⟩,
  ⟨``Strings.codeOf, [v 'a'], v (Strings.codeOf 'a')⟩,
  ⟨``Strings.initial, [v 'b'], v (Strings.initial 'b')⟩,
  ⟨``Strings.codeOf, [v 'b'], v (Strings.codeOf 'b')⟩,
  ⟨``Strings.initial, [v '語'], v (Strings.initial '語')⟩,
  ⟨``Strings.codeOf, [v '語'], v (Strings.codeOf '語')⟩,
  ⟨``Arrays.sum, [v (#[] : Array Nat)], v (Arrays.sum #[])⟩,
  ⟨``Arrays.sum, [v (#[5] : Array Nat)], v (Arrays.sum #[5])⟩,
  ⟨``Arrays.sum, [v (#[3, 1, 2] : Array Nat)], v (Arrays.sum #[3, 1, 2])⟩,
  ⟨``Arrays.sum, [v (#[4, 8, 15, 16, 23, 42] : Array Nat)], v (Arrays.sum #[4, 8, 15, 16, 23, 42])⟩,
  ⟨``Arrays.double, [v (#[] : Array Nat)], v (Arrays.double #[])⟩,
  ⟨``Arrays.double, [v (#[5] : Array Nat)], v (Arrays.double #[5])⟩,
  ⟨``Arrays.double, [v (#[3, 1, 2] : Array Nat)], v (Arrays.double #[3, 1, 2])⟩,
  ⟨``Arrays.double, [v (#[4, 8, 15, 16, 23, 42] : Array Nat)], v (Arrays.double #[4, 8, 15, 16, 23, 42])⟩,
  ⟨``Arrays.size, [v (#[] : Array Nat)], v (Arrays.size #[])⟩,
  ⟨``Arrays.size, [v (#[5] : Array Nat)], v (Arrays.size #[5])⟩,
  ⟨``Arrays.size, [v (#[3, 1, 2] : Array Nat)], v (Arrays.size #[3, 1, 2])⟩,
  ⟨``Arrays.size, [v (#[4, 8, 15, 16, 23, 42] : Array Nat)], v (Arrays.size #[4, 8, 15, 16, 23, 42])⟩,
  ⟨``Arrays.evens, [v (#[] : Array Nat)], v (Arrays.evens #[])⟩,
  ⟨``Arrays.evens, [v (#[5] : Array Nat)], v (Arrays.evens #[5])⟩,
  ⟨``Arrays.evens, [v (#[3, 1, 2] : Array Nat)], v (Arrays.evens #[3, 1, 2])⟩,
  ⟨``Arrays.evens, [v (#[4, 8, 15, 16, 23, 42] : Array Nat)], v (Arrays.evens #[4, 8, 15, 16, 23, 42])⟩,
  ⟨``Arrays.dropLast, [v (#[] : Array Nat)], v (Arrays.dropLast #[])⟩,
  ⟨``Arrays.dropLast, [v (#[5] : Array Nat)], v (Arrays.dropLast #[5])⟩,
  ⟨``Arrays.dropLast, [v (#[3, 1, 2] : Array Nat)], v (Arrays.dropLast #[3, 1, 2])⟩,
  ⟨``Arrays.dropLast, [v (#[4, 8, 15, 16, 23, 42] : Array Nat)], v (Arrays.dropLast #[4, 8, 15, 16, 23, 42])⟩,
  ⟨``Arrays.inserted, [v (#[] : Array String), v 0], v (Arrays.inserted (#[] : Array String) 0)⟩,
  ⟨``Arrays.inserted, [v (#[] : Array String), v 1], v (Arrays.inserted (#[] : Array String) 1)⟩,
  ⟨``Arrays.inserted, [v (#["a"] : Array String), v 0], v (Arrays.inserted (#["a"] : Array String) 0)⟩,
  ⟨``Arrays.inserted, [v (#["a"] : Array String), v 1], v (Arrays.inserted (#["a"] : Array String) 1)⟩,
  ⟨``Arrays.inserted, [v (#["a", "b", "c"] : Array String), v 1], v (Arrays.inserted (#["a", "b", "c"] : Array String) 1)⟩,
  ⟨``Arrays.inserted, [v (#["a", "b", "c"] : Array String), v 3], v (Arrays.inserted (#["a", "b", "c"] : Array String) 3)⟩,
  ⟨``Arrays.inserted, [v (#["a", "b", "c"] : Array String), v 4], v (Arrays.inserted (#["a", "b", "c"] : Array String) 4)⟩,
  ⟨``Arrays.insertedInner, [v (#[#[1], #[2]] : Array (Array Nat)), v 0], v (Arrays.insertedInner (#[#[1], #[2]] : Array (Array Nat)) 0)⟩,
  ⟨``Arrays.insertedInner, [v (#[#[1], #[2]] : Array (Array Nat)), v 1], v (Arrays.insertedInner (#[#[1], #[2]] : Array (Array Nat)) 1)⟩,
  ⟨``Arrays.insertedInner, [v (#[#[1], #[2]] : Array (Array Nat)), v 2], v (Arrays.insertedInner (#[#[1], #[2]] : Array (Array Nat)) 2)⟩,
  ⟨``Arrays.insertSort, [v (#[] : Array Nat)], v (Arrays.insertSort (#[] : Array Nat))⟩,
  ⟨``Arrays.insertSort, [v (#[3, 1, 2] : Array Nat)], v (Arrays.insertSort (#[3, 1, 2] : Array Nat))⟩,
  ⟨``Arrays.insertSort, [v (#[5, 5, 1, 9, 0, 5] : Array Nat)], v (Arrays.insertSort (#[5, 5, 1, 9, 0, 5] : Array Nat))⟩,
  ⟨``Arrays.insertSort, [v ((Array.range 300).reverse : Array Nat)], v (Arrays.insertSort ((Array.range 300).reverse : Array Nat))⟩,
  ⟨``Arrays.swapEnds, [v (#[] : Array Nat)], v (Arrays.swapEnds #[])⟩,
  ⟨``Arrays.swapEnds, [v (#[5] : Array Nat)], v (Arrays.swapEnds #[5])⟩,
  ⟨``Arrays.swapEnds, [v (#[3, 1, 2] : Array Nat)], v (Arrays.swapEnds #[3, 1, 2])⟩,
  ⟨``Arrays.swapEnds, [v (#[4, 8, 15, 16, 23, 42] : Array Nat)], v (Arrays.swapEnds #[4, 8, 15, 16, 23, 42])⟩,
  ⟨``Arrays.rev, [v (#[] : Array Nat)], v (Arrays.rev #[])⟩,
  ⟨``Arrays.rev, [v (#[5] : Array Nat)], v (Arrays.rev #[5])⟩,
  ⟨``Arrays.rev, [v (#[3, 1, 2] : Array Nat)], v (Arrays.rev #[3, 1, 2])⟩,
  ⟨``Arrays.rev, [v (#[4, 8, 15, 16, 23, 42] : Array Nat)], v (Arrays.rev #[4, 8, 15, 16, 23, 42])⟩,
  ⟨``Arrays.sorted, [v (#[] : Array Nat)], v (Arrays.sorted #[])⟩,
  ⟨``Arrays.sorted, [v (#[5] : Array Nat)], v (Arrays.sorted #[5])⟩,
  ⟨``Arrays.sorted, [v (#[3, 1, 2] : Array Nat)], v (Arrays.sorted #[3, 1, 2])⟩,
  ⟨``Arrays.sorted, [v (#[4, 8, 15, 16, 23, 42] : Array Nat)], v (Arrays.sorted #[4, 8, 15, 16, 23, 42])⟩,
  ⟨``Arrays.loopSum, [v (#[] : Array Nat)], v (Arrays.loopSum #[])⟩,
  ⟨``Arrays.loopSum, [v (#[5] : Array Nat)], v (Arrays.loopSum #[5])⟩,
  ⟨``Arrays.loopSum, [v (#[3, 1, 2] : Array Nat)], v (Arrays.loopSum #[3, 1, 2])⟩,
  ⟨``Arrays.loopSum, [v (#[4, 8, 15, 16, 23, 42] : Array Nat)], v (Arrays.loopSum #[4, 8, 15, 16, 23, 42])⟩,
  ⟨``Arrays.fork, [v (#[] : Array Nat)], v (Arrays.fork #[])⟩,
  ⟨``Arrays.fork, [v (#[5] : Array Nat)], v (Arrays.fork #[5])⟩,
  ⟨``Arrays.fork, [v (#[3, 1, 2] : Array Nat)], v (Arrays.fork #[3, 1, 2])⟩,
  ⟨``Arrays.fork, [v (#[4, 8, 15, 16, 23, 42] : Array Nat)], v (Arrays.fork #[4, 8, 15, 16, 23, 42])⟩,
  ⟨``Arrays.forkSet, [v (#[5] : Array Nat)], v (Arrays.forkSet #[5])⟩,
  ⟨``Arrays.forkSet, [v (#[3, 1, 2] : Array Nat)], v (Arrays.forkSet #[3, 1, 2])⟩,
  ⟨``Arrays.forkSet, [v (#[4, 8, 15, 16, 23, 42] : Array Nat)], v (Arrays.forkSet #[4, 8, 15, 16, 23, 42])⟩,
  ⟨``Arrays.capturedTwice, [v 2], v (Arrays.capturedTwice 2)⟩,
  ⟨``Arrays.capturedPartial, [v 2], v (Arrays.capturedPartial 2)⟩,
  ⟨``Arrays.setAt, [v (#[3, 1, 2] : Array Nat), v 0, v 7], v (Arrays.setAt #[3, 1, 2] 0 7)⟩,
  ⟨``Arrays.setAt, [v (#[3, 1, 2] : Array Nat), v 2, v 7], v (Arrays.setAt #[3, 1, 2] 2 7)⟩,
  ⟨``Arrays.getOr, [v (#[3, 1, 2] : Array Nat), v 0], v (Arrays.getOr #[3, 1, 2] 0)⟩,
  ⟨``Arrays.getOpt, [v (#[3, 1, 2] : Array Nat), v 0], v (Arrays.getOpt #[3, 1, 2] 0)⟩,
  ⟨``Arrays.getOr, [v (#[3, 1, 2] : Array Nat), v 2], v (Arrays.getOr #[3, 1, 2] 2)⟩,
  ⟨``Arrays.getOpt, [v (#[3, 1, 2] : Array Nat), v 2], v (Arrays.getOpt #[3, 1, 2] 2)⟩,
  ⟨``Arrays.getOr, [v (#[3, 1, 2] : Array Nat), v 3], v (Arrays.getOr #[3, 1, 2] 3)⟩,
  ⟨``Arrays.getOpt, [v (#[3, 1, 2] : Array Nat), v 3], v (Arrays.getOpt #[3, 1, 2] 3)⟩,
  ⟨``Arrays.zeros, [v 0], v (Arrays.zeros 0)⟩,
  ⟨``Arrays.upTo, [v 0], v (Arrays.upTo 0)⟩,
  ⟨``Arrays.squares, [v 0], v (Arrays.squares 0)⟩,
  ⟨``Arrays.grid, [v 0], v (Arrays.grid 0)⟩,
  ⟨``Arrays.zeros, [v 1], v (Arrays.zeros 1)⟩,
  ⟨``Arrays.upTo, [v 1], v (Arrays.upTo 1)⟩,
  ⟨``Arrays.squares, [v 1], v (Arrays.squares 1)⟩,
  ⟨``Arrays.grid, [v 1], v (Arrays.grid 1)⟩,
  ⟨``Arrays.zeros, [v 5], v (Arrays.zeros 5)⟩,
  ⟨``Arrays.upTo, [v 5], v (Arrays.upTo 5)⟩,
  ⟨``Arrays.squares, [v 5], v (Arrays.squares 5)⟩,
  ⟨``Arrays.grid, [v 5], v (Arrays.grid 5)⟩,
  ⟨``Arrays.sieve, [v 1], v (Arrays.sieve 1)⟩,
  ⟨``Arrays.sieve, [v 2], v (Arrays.sieve 2)⟩,
  ⟨``Arrays.sieve, [v 50], v (Arrays.sieve 50)⟩,
  ⟨``Arrays.sieve, [v 1000], v (Arrays.sieve 1000)⟩,
  ⟨``Arrays.roundTrip, [v ([] : List Nat)], v (Arrays.roundTrip [])⟩,
  ⟨``Arrays.roundTrip, [v ([1, 2, 3] : List Nat)], v (Arrays.roundTrip [1, 2, 3])⟩,
  ⟨``Arrays.append, [v (#[] : Array Nat), v (#[] : Array Nat)], v (Arrays.append #[] #[])⟩,
  ⟨``Arrays.append, [v (#[1] : Array Nat), v (#[] : Array Nat)], v (Arrays.append #[1] #[])⟩,
  ⟨``Arrays.append, [v (#[1, 2] : Array Nat), v (#[3] : Array Nat)], v (Arrays.append #[1, 2] #[3])⟩,
  ⟨``Arrays.slice, [v (#[4, 8, 15, 16] : Array Nat), v 0, v 2], v (Arrays.slice #[4, 8, 15, 16] 0 2)⟩,
  ⟨``Arrays.slice, [v (#[4, 8, 15, 16] : Array Nat), v 1, v 9], v (Arrays.slice #[4, 8, 15, 16] 1 9)⟩,
  ⟨``Arrays.slice, [v (#[4, 8, 15, 16] : Array Nat), v 3, v 1], v (Arrays.slice #[4, 8, 15, 16] 3 1)⟩,
  ⟨``Arrays.slice, [v (#[4, 8, 15, 16] : Array Nat), v 2, v 2], v (Arrays.slice #[4, 8, 15, 16] 2 2)⟩,
  ⟨``Arrays.bumpRows, [v (#[] : Array (Array Nat))], v (Arrays.bumpRows #[])⟩,
  ⟨``Arrays.bumpRows, [v (#[#[1]] : Array (Array Nat))], v (Arrays.bumpRows #[#[1]])⟩,
  ⟨``Arrays.bumpRows, [v (#[#[1, 2], #[3], #[4]] : Array (Array Nat))], v (Arrays.bumpRows #[#[1, 2], #[3], #[4]])⟩,
  ⟨``Arrays.sorted, [v (Array.range 500).reverse], v (Arrays.sorted (Array.range 500).reverse)⟩,
  ⟨``Arrays.getBang, [v (#[3, 1, 2] : Array Nat), v 2], v (Arrays.getBang #[3, 1, 2] 2)⟩,
  ⟨``Arrays.rowBang, [v (#[#[1], #[2]] : Array (Array Nat)), v 1], v (Arrays.rowBang #[#[1], #[2]] 1)⟩,
  ⟨``Arrays.sum, [v (Array.range 5000)], v (Arrays.sum (Array.range 5000))⟩,
  ⟨``UIntOps.arith8, [v (0 : UInt8), v (0 : UInt8)], v (UIntOps.arith8 0 0)⟩,
  ⟨``UIntOps.arith8, [v (1 : UInt8), v (0 : UInt8)], v (UIntOps.arith8 1 0)⟩,
  ⟨``UIntOps.arith8, [v (0 : UInt8), v (1 : UInt8)], v (UIntOps.arith8 0 1)⟩,
  ⟨``UIntOps.arith8, [v (3 : UInt8), v (5 : UInt8)], v (UIntOps.arith8 3 5)⟩,
  ⟨``UIntOps.arith8, [v (255 : UInt8), v (255 : UInt8)], v (UIntOps.arith8 255 255)⟩,
  ⟨``UIntOps.arith8, [v (255 : UInt8), v (1 : UInt8)], v (UIntOps.arith8 255 1)⟩,
  ⟨``UIntOps.arith8, [v (128 : UInt8), v (2 : UInt8)], v (UIntOps.arith8 128 2)⟩,
  ⟨``UIntOps.arith8, [v (200 : UInt8), v (77 : UInt8)], v (UIntOps.arith8 200 77)⟩,
  ⟨``UIntOps.arith8, [v (7 : UInt8), v (254 : UInt8)], v (UIntOps.arith8 7 254)⟩,
  ⟨``UIntOps.arith16, [v (0 : UInt16), v (0 : UInt16)], v (UIntOps.arith16 0 0)⟩,
  ⟨``UIntOps.arith16, [v (1 : UInt16), v (0 : UInt16)], v (UIntOps.arith16 1 0)⟩,
  ⟨``UIntOps.arith16, [v (0 : UInt16), v (1 : UInt16)], v (UIntOps.arith16 0 1)⟩,
  ⟨``UIntOps.arith16, [v (3 : UInt16), v (5 : UInt16)], v (UIntOps.arith16 3 5)⟩,
  ⟨``UIntOps.arith16, [v (65535 : UInt16), v (65535 : UInt16)], v (UIntOps.arith16 65535 65535)⟩,
  ⟨``UIntOps.arith16, [v (65535 : UInt16), v (1 : UInt16)], v (UIntOps.arith16 65535 1)⟩,
  ⟨``UIntOps.arith16, [v (32768 : UInt16), v (2 : UInt16)], v (UIntOps.arith16 32768 2)⟩,
  ⟨``UIntOps.arith16, [v (200 : UInt16), v (77 : UInt16)], v (UIntOps.arith16 200 77)⟩,
  ⟨``UIntOps.arith16, [v (7 : UInt16), v (65534 : UInt16)], v (UIntOps.arith16 7 65534)⟩,
  ⟨``UIntOps.arith32, [v (0 : UInt32), v (0 : UInt32)], v (UIntOps.arith32 0 0)⟩,
  ⟨``UIntOps.arith32, [v (1 : UInt32), v (0 : UInt32)], v (UIntOps.arith32 1 0)⟩,
  ⟨``UIntOps.arith32, [v (0 : UInt32), v (1 : UInt32)], v (UIntOps.arith32 0 1)⟩,
  ⟨``UIntOps.arith32, [v (3 : UInt32), v (5 : UInt32)], v (UIntOps.arith32 3 5)⟩,
  ⟨``UIntOps.arith32, [v (4294967295 : UInt32), v (4294967295 : UInt32)], v (UIntOps.arith32 4294967295 4294967295)⟩,
  ⟨``UIntOps.arith32, [v (4294967295 : UInt32), v (1 : UInt32)], v (UIntOps.arith32 4294967295 1)⟩,
  ⟨``UIntOps.arith32, [v (2147483648 : UInt32), v (2 : UInt32)], v (UIntOps.arith32 2147483648 2)⟩,
  ⟨``UIntOps.arith32, [v (200 : UInt32), v (77 : UInt32)], v (UIntOps.arith32 200 77)⟩,
  ⟨``UIntOps.arith32, [v (7 : UInt32), v (4294967294 : UInt32)], v (UIntOps.arith32 7 4294967294)⟩,
  ⟨``UIntOps.arith64, [v (0 : UInt64), v (0 : UInt64)], v (UIntOps.arith64 0 0)⟩,
  ⟨``UIntOps.arith64, [v (1 : UInt64), v (0 : UInt64)], v (UIntOps.arith64 1 0)⟩,
  ⟨``UIntOps.arith64, [v (0 : UInt64), v (1 : UInt64)], v (UIntOps.arith64 0 1)⟩,
  ⟨``UIntOps.arith64, [v (3 : UInt64), v (5 : UInt64)], v (UIntOps.arith64 3 5)⟩,
  ⟨``UIntOps.arith64, [v (18446744073709551615 : UInt64), v (18446744073709551615 : UInt64)], v (UIntOps.arith64 18446744073709551615 18446744073709551615)⟩,
  ⟨``UIntOps.arith64, [v (18446744073709551615 : UInt64), v (1 : UInt64)], v (UIntOps.arith64 18446744073709551615 1)⟩,
  ⟨``UIntOps.arith64, [v (9223372036854775808 : UInt64), v (2 : UInt64)], v (UIntOps.arith64 9223372036854775808 2)⟩,
  ⟨``UIntOps.arith64, [v (200 : UInt64), v (77 : UInt64)], v (UIntOps.arith64 200 77)⟩,
  ⟨``UIntOps.arith64, [v (7 : UInt64), v (18446744073709551614 : UInt64)], v (UIntOps.arith64 7 18446744073709551614)⟩,
  ⟨``UIntOps.arithSize, [v (0 : USize), v (0 : USize)], v (UIntOps.arithSize 0 0)⟩,
  ⟨``UIntOps.arithSize, [v (1 : USize), v (0 : USize)], v (UIntOps.arithSize 1 0)⟩,
  ⟨``UIntOps.arithSize, [v (0 : USize), v (1 : USize)], v (UIntOps.arithSize 0 1)⟩,
  ⟨``UIntOps.arithSize, [v (3 : USize), v (5 : USize)], v (UIntOps.arithSize 3 5)⟩,
  ⟨``UIntOps.arithSize, [v (18446744073709551615 : USize), v (18446744073709551615 : USize)], v (UIntOps.arithSize 18446744073709551615 18446744073709551615)⟩,
  ⟨``UIntOps.arithSize, [v (18446744073709551615 : USize), v (1 : USize)], v (UIntOps.arithSize 18446744073709551615 1)⟩,
  ⟨``UIntOps.arithSize, [v (9223372036854775808 : USize), v (2 : USize)], v (UIntOps.arithSize 9223372036854775808 2)⟩,
  ⟨``UIntOps.arithSize, [v (200 : USize), v (77 : USize)], v (UIntOps.arithSize 200 77)⟩,
  ⟨``UIntOps.arithSize, [v (7 : USize), v (18446744073709551614 : USize)], v (UIntOps.arithSize 7 18446744073709551614)⟩,
  ⟨``UIntOps.divMod8, [v (0 : UInt8), v (0 : UInt8)], v (UIntOps.divMod8 0 0)⟩,
  ⟨``UIntOps.divMod8, [v (1 : UInt8), v (0 : UInt8)], v (UIntOps.divMod8 1 0)⟩,
  ⟨``UIntOps.divMod8, [v (0 : UInt8), v (1 : UInt8)], v (UIntOps.divMod8 0 1)⟩,
  ⟨``UIntOps.divMod8, [v (3 : UInt8), v (5 : UInt8)], v (UIntOps.divMod8 3 5)⟩,
  ⟨``UIntOps.divMod8, [v (255 : UInt8), v (255 : UInt8)], v (UIntOps.divMod8 255 255)⟩,
  ⟨``UIntOps.divMod8, [v (255 : UInt8), v (1 : UInt8)], v (UIntOps.divMod8 255 1)⟩,
  ⟨``UIntOps.divMod8, [v (128 : UInt8), v (2 : UInt8)], v (UIntOps.divMod8 128 2)⟩,
  ⟨``UIntOps.divMod8, [v (200 : UInt8), v (77 : UInt8)], v (UIntOps.divMod8 200 77)⟩,
  ⟨``UIntOps.divMod8, [v (7 : UInt8), v (254 : UInt8)], v (UIntOps.divMod8 7 254)⟩,
  ⟨``UIntOps.divMod64, [v (0 : UInt64), v (0 : UInt64)], v (UIntOps.divMod64 0 0)⟩,
  ⟨``UIntOps.divMod64, [v (1 : UInt64), v (0 : UInt64)], v (UIntOps.divMod64 1 0)⟩,
  ⟨``UIntOps.divMod64, [v (0 : UInt64), v (1 : UInt64)], v (UIntOps.divMod64 0 1)⟩,
  ⟨``UIntOps.divMod64, [v (3 : UInt64), v (5 : UInt64)], v (UIntOps.divMod64 3 5)⟩,
  ⟨``UIntOps.divMod64, [v (18446744073709551615 : UInt64), v (18446744073709551615 : UInt64)], v (UIntOps.divMod64 18446744073709551615 18446744073709551615)⟩,
  ⟨``UIntOps.divMod64, [v (18446744073709551615 : UInt64), v (1 : UInt64)], v (UIntOps.divMod64 18446744073709551615 1)⟩,
  ⟨``UIntOps.divMod64, [v (9223372036854775808 : UInt64), v (2 : UInt64)], v (UIntOps.divMod64 9223372036854775808 2)⟩,
  ⟨``UIntOps.divMod64, [v (200 : UInt64), v (77 : UInt64)], v (UIntOps.divMod64 200 77)⟩,
  ⟨``UIntOps.divMod64, [v (7 : UInt64), v (18446744073709551614 : UInt64)], v (UIntOps.divMod64 7 18446744073709551614)⟩,
  ⟨``UIntOps.bits8, [v (0 : UInt8), v (0 : UInt8)], v (UIntOps.bits8 0 0)⟩,
  ⟨``UIntOps.bits8, [v (1 : UInt8), v (0 : UInt8)], v (UIntOps.bits8 1 0)⟩,
  ⟨``UIntOps.bits8, [v (0 : UInt8), v (1 : UInt8)], v (UIntOps.bits8 0 1)⟩,
  ⟨``UIntOps.bits8, [v (3 : UInt8), v (5 : UInt8)], v (UIntOps.bits8 3 5)⟩,
  ⟨``UIntOps.bits8, [v (255 : UInt8), v (255 : UInt8)], v (UIntOps.bits8 255 255)⟩,
  ⟨``UIntOps.bits8, [v (255 : UInt8), v (1 : UInt8)], v (UIntOps.bits8 255 1)⟩,
  ⟨``UIntOps.bits8, [v (128 : UInt8), v (2 : UInt8)], v (UIntOps.bits8 128 2)⟩,
  ⟨``UIntOps.bits8, [v (200 : UInt8), v (77 : UInt8)], v (UIntOps.bits8 200 77)⟩,
  ⟨``UIntOps.bits8, [v (7 : UInt8), v (254 : UInt8)], v (UIntOps.bits8 7 254)⟩,
  ⟨``UIntOps.bits64, [v (0 : UInt64), v (0 : UInt64)], v (UIntOps.bits64 0 0)⟩,
  ⟨``UIntOps.bits64, [v (1 : UInt64), v (0 : UInt64)], v (UIntOps.bits64 1 0)⟩,
  ⟨``UIntOps.bits64, [v (0 : UInt64), v (1 : UInt64)], v (UIntOps.bits64 0 1)⟩,
  ⟨``UIntOps.bits64, [v (3 : UInt64), v (5 : UInt64)], v (UIntOps.bits64 3 5)⟩,
  ⟨``UIntOps.bits64, [v (18446744073709551615 : UInt64), v (18446744073709551615 : UInt64)], v (UIntOps.bits64 18446744073709551615 18446744073709551615)⟩,
  ⟨``UIntOps.bits64, [v (18446744073709551615 : UInt64), v (1 : UInt64)], v (UIntOps.bits64 18446744073709551615 1)⟩,
  ⟨``UIntOps.bits64, [v (9223372036854775808 : UInt64), v (2 : UInt64)], v (UIntOps.bits64 9223372036854775808 2)⟩,
  ⟨``UIntOps.bits64, [v (200 : UInt64), v (77 : UInt64)], v (UIntOps.bits64 200 77)⟩,
  ⟨``UIntOps.bits64, [v (7 : UInt64), v (18446744073709551614 : UInt64)], v (UIntOps.bits64 7 18446744073709551614)⟩,
  ⟨``UIntOps.shifts8, [v (1 : UInt8), v (0 : UInt8)], v (UIntOps.shifts8 1 0)⟩,
  ⟨``UIntOps.shifts8, [v (1 : UInt8), v (7 : UInt8)], v (UIntOps.shifts8 1 7)⟩,
  ⟨``UIntOps.shifts8, [v (1 : UInt8), v (8 : UInt8)], v (UIntOps.shifts8 1 8)⟩,
  ⟨``UIntOps.shifts8, [v (255 : UInt8), v (11 : UInt8)], v (UIntOps.shifts8 255 11)⟩,
  ⟨``UIntOps.shifts8, [v (255 : UInt8), v (3 : UInt8)], v (UIntOps.shifts8 255 3)⟩,
  ⟨``UIntOps.shifts8, [v (90 : UInt8), v (17 : UInt8)], v (UIntOps.shifts8 90 17)⟩,
  ⟨``UIntOps.shifts8, [v (255 : UInt8), v (255 : UInt8)], v (UIntOps.shifts8 255 255)⟩,
  ⟨``UIntOps.shifts32, [v (1 : UInt32), v (0 : UInt32)], v (UIntOps.shifts32 1 0)⟩,
  ⟨``UIntOps.shifts32, [v (1 : UInt32), v (31 : UInt32)], v (UIntOps.shifts32 1 31)⟩,
  ⟨``UIntOps.shifts32, [v (1 : UInt32), v (32 : UInt32)], v (UIntOps.shifts32 1 32)⟩,
  ⟨``UIntOps.shifts32, [v (4294967295 : UInt32), v (35 : UInt32)], v (UIntOps.shifts32 4294967295 35)⟩,
  ⟨``UIntOps.shifts32, [v (4294967295 : UInt32), v (3 : UInt32)], v (UIntOps.shifts32 4294967295 3)⟩,
  ⟨``UIntOps.shifts32, [v (90 : UInt32), v (65 : UInt32)], v (UIntOps.shifts32 90 65)⟩,
  ⟨``UIntOps.shifts32, [v (4294967295 : UInt32), v (255 : UInt32)], v (UIntOps.shifts32 4294967295 255)⟩,
  ⟨``UIntOps.shifts64, [v (1 : UInt64), v (0 : UInt64)], v (UIntOps.shifts64 1 0)⟩,
  ⟨``UIntOps.shifts64, [v (1 : UInt64), v (63 : UInt64)], v (UIntOps.shifts64 1 63)⟩,
  ⟨``UIntOps.shifts64, [v (1 : UInt64), v (64 : UInt64)], v (UIntOps.shifts64 1 64)⟩,
  ⟨``UIntOps.shifts64, [v (18446744073709551615 : UInt64), v (67 : UInt64)], v (UIntOps.shifts64 18446744073709551615 67)⟩,
  ⟨``UIntOps.shifts64, [v (18446744073709551615 : UInt64), v (3 : UInt64)], v (UIntOps.shifts64 18446744073709551615 3)⟩,
  ⟨``UIntOps.shifts64, [v (90 : UInt64), v (129 : UInt64)], v (UIntOps.shifts64 90 129)⟩,
  ⟨``UIntOps.shifts64, [v (18446744073709551615 : UInt64), v (255 : UInt64)], v (UIntOps.shifts64 18446744073709551615 255)⟩,
  ⟨``UIntOps.lt16, [v (1 : UInt16), v (2 : UInt16)], v (UIntOps.lt16 1 2)⟩,
  ⟨``UIntOps.lt16, [v (2 : UInt16), v (1 : UInt16)], v (UIntOps.lt16 2 1)⟩,
  ⟨``UIntOps.lt16, [v (2 : UInt16), v (2 : UInt16)], v (UIntOps.lt16 2 2)⟩,
  ⟨``UIntOps.lt16, [v (65535 : UInt16), v (0 : UInt16)], v (UIntOps.lt16 65535 0)⟩,
  ⟨``UIntOps.le32, [v (1 : UInt32), v (2 : UInt32)], v (UIntOps.le32 1 2)⟩,
  ⟨``UIntOps.le32, [v (2 : UInt32), v (1 : UInt32)], v (UIntOps.le32 2 1)⟩,
  ⟨``UIntOps.le32, [v (2 : UInt32), v (2 : UInt32)], v (UIntOps.le32 2 2)⟩,
  ⟨``UIntOps.eq64, [v (18446744073709551615 : UInt64), v (18446744073709551615 : UInt64)], v (UIntOps.eq64 18446744073709551615 18446744073709551615)⟩,
  ⟨``UIntOps.eq64, [v (1 : UInt64), v (2 : UInt64)], v (UIntOps.eq64 1 2)⟩,
  ⟨``UIntOps.ofNat8, [v (0 : Nat)], v (UIntOps.ofNat8 (0 : Nat))⟩,
  ⟨``UIntOps.ofNat8, [v (255 : Nat)], v (UIntOps.ofNat8 (255 : Nat))⟩,
  ⟨``UIntOps.ofNat8, [v (256 : Nat)], v (UIntOps.ofNat8 (256 : Nat))⟩,
  ⟨``UIntOps.ofNat8, [v (1000 : Nat)], v (UIntOps.ofNat8 (1000 : Nat))⟩,
  ⟨``UIntOps.ofNat8, [v (huge : Nat)], v (UIntOps.ofNat8 (huge : Nat))⟩,
  ⟨``UIntOps.ofNat64, [v (0 : Nat)], v (UIntOps.ofNat64 (0 : Nat))⟩,
  ⟨``UIntOps.ofNat64, [v (18446744073709551615 : Nat)], v (UIntOps.ofNat64 (18446744073709551615 : Nat))⟩,
  ⟨``UIntOps.ofNat64, [v (18446744073709551616 : Nat)], v (UIntOps.ofNat64 (18446744073709551616 : Nat))⟩,
  ⟨``UIntOps.ofNat64, [v (huge : Nat)], v (UIntOps.ofNat64 (huge : Nat))⟩,
  ⟨``UIntOps.ofNatSize, [v (0 : Nat)], v (UIntOps.ofNatSize (0 : Nat))⟩,
  ⟨``UIntOps.ofNatSize, [v (18446744073709551615 : Nat)], v (UIntOps.ofNatSize (18446744073709551615 : Nat))⟩,
  ⟨``UIntOps.ofNatSize, [v (18446744073709551621 : Nat)], v (UIntOps.ofNatSize (18446744073709551621 : Nat))⟩,
  ⟨``UIntOps.ofNatSize, [v (huge : Nat)], v (UIntOps.ofNatSize (huge : Nat))⟩,
  ⟨``UIntOps.toNat32, [v (0 : UInt32)], v (UIntOps.toNat32 (0 : UInt32))⟩,
  ⟨``UIntOps.toNat32, [v (4294967295 : UInt32)], v (UIntOps.toNat32 (4294967295 : UInt32))⟩,
  ⟨``UIntOps.narrow, [v (0 : UInt64)], v (UIntOps.narrow (0 : UInt64))⟩,
  ⟨``UIntOps.narrow, [v (255 : UInt64)], v (UIntOps.narrow (255 : UInt64))⟩,
  ⟨``UIntOps.narrow, [v (256 : UInt64)], v (UIntOps.narrow (256 : UInt64))⟩,
  ⟨``UIntOps.narrow, [v (18446744073709551615 : UInt64)], v (UIntOps.narrow (18446744073709551615 : UInt64))⟩,
  ⟨``UIntOps.narrow16, [v (65535 : UInt32)], v (UIntOps.narrow16 (65535 : UInt32))⟩,
  ⟨``UIntOps.narrow16, [v (65536 : UInt32)], v (UIntOps.narrow16 (65536 : UInt32))⟩,
  ⟨``UIntOps.narrow16, [v (4294967295 : UInt32)], v (UIntOps.narrow16 (4294967295 : UInt32))⟩,
  ⟨``UIntOps.widen, [v (0 : UInt8)], v (UIntOps.widen (0 : UInt8))⟩,
  ⟨``UIntOps.widen, [v (255 : UInt8)], v (UIntOps.widen (255 : UInt8))⟩,
  ⟨``UIntOps.sizeTo32, [v (18446744073709551615 : USize)], v (UIntOps.sizeTo32 (18446744073709551615 : USize))⟩,
  ⟨``UIntOps.sizeTo32, [v (4294967296 : USize)], v (UIntOps.sizeTo32 (4294967296 : USize))⟩,
  ⟨``UIntOps.sizeTo32, [v (7 : USize)], v (UIntOps.sizeTo32 (7 : USize))⟩,
  ⟨``UIntOps.log2, [v (0 : UInt64)], v (UIntOps.log2 (0 : UInt64))⟩,
  ⟨``UIntOps.log2, [v (1 : UInt64)], v (UIntOps.log2 (1 : UInt64))⟩,
  ⟨``UIntOps.log2, [v (2 : UInt64)], v (UIntOps.log2 (2 : UInt64))⟩,
  ⟨``UIntOps.log2, [v (18446744073709551615 : UInt64)], v (UIntOps.log2 (18446744073709551615 : UInt64))⟩,
  ⟨``UIntOps.log2, [v (9223372036854775808 : UInt64)], v (UIntOps.log2 (9223372036854775808 : UInt64))⟩,
  ⟨``UIntOps.ofBool, [v (true : Bool)], v (UIntOps.ofBool (true : Bool))⟩,
  ⟨``UIntOps.ofBool, [v (false : Bool)], v (UIntOps.ofBool (false : Bool))⟩,
  ⟨``UIntOps.classify, [v (0 : UInt8)], v (UIntOps.classify (0 : UInt8))⟩,
  ⟨``UIntOps.classify, [v (255 : UInt8)], v (UIntOps.classify (255 : UInt8))⟩,
  ⟨``UIntOps.classify, [v (7 : UInt8)], v (UIntOps.classify (7 : UInt8))⟩,
  ⟨``UIntOps.fnv1a, [v ([] : List UInt8)], v (UIntOps.fnv1a [])⟩,
  ⟨``UIntOps.fnv1a, [v ([1, 2, 3] : List UInt8)], v (UIntOps.fnv1a [1, 2, 3])⟩,
  ⟨``UIntOps.fnv1a, [v ([255, 0, 128, 77, 255, 255, 1, 9] : List UInt8)], v (UIntOps.fnv1a [255, 0, 128, 77, 255, 255, 1, 9])⟩,
  ⟨``UIntOps.wordBits, [], v UIntOps.wordBits⟩,
  ⟨``IntOps.arith, [v (7 : Int), v (2 : Int)], v (IntOps.arith (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.arith, [v (-7 : Int), v (2 : Int)], v (IntOps.arith (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.arith, [v (7 : Int), v (-2 : Int)], v (IntOps.arith (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.arith, [v (-7 : Int), v (-2 : Int)], v (IntOps.arith (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.arith, [v (7 : Int), v (0 : Int)], v (IntOps.arith (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.arith, [v (-7 : Int), v (0 : Int)], v (IntOps.arith (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.arith, [v (0 : Int), v (3 : Int)], v (IntOps.arith (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.arith, [v (6 : Int), v (3 : Int)], v (IntOps.arith (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.arith, [v (-6 : Int), v (3 : Int)], v (IntOps.arith (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.arith, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.arith (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.arith, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.arith (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.ediv, [v (7 : Int), v (2 : Int)], v (IntOps.ediv (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.ediv, [v (-7 : Int), v (2 : Int)], v (IntOps.ediv (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.ediv, [v (7 : Int), v (-2 : Int)], v (IntOps.ediv (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.ediv, [v (-7 : Int), v (-2 : Int)], v (IntOps.ediv (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.ediv, [v (7 : Int), v (0 : Int)], v (IntOps.ediv (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.ediv, [v (-7 : Int), v (0 : Int)], v (IntOps.ediv (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.ediv, [v (0 : Int), v (3 : Int)], v (IntOps.ediv (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.ediv, [v (6 : Int), v (3 : Int)], v (IntOps.ediv (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.ediv, [v (-6 : Int), v (3 : Int)], v (IntOps.ediv (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.ediv, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.ediv (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.ediv, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.ediv (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.emod, [v (7 : Int), v (2 : Int)], v (IntOps.emod (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.emod, [v (-7 : Int), v (2 : Int)], v (IntOps.emod (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.emod, [v (7 : Int), v (-2 : Int)], v (IntOps.emod (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.emod, [v (-7 : Int), v (-2 : Int)], v (IntOps.emod (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.emod, [v (7 : Int), v (0 : Int)], v (IntOps.emod (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.emod, [v (-7 : Int), v (0 : Int)], v (IntOps.emod (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.emod, [v (0 : Int), v (3 : Int)], v (IntOps.emod (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.emod, [v (6 : Int), v (3 : Int)], v (IntOps.emod (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.emod, [v (-6 : Int), v (3 : Int)], v (IntOps.emod (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.emod, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.emod (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.emod, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.emod (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.tdiv, [v (7 : Int), v (2 : Int)], v (IntOps.tdiv (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.tdiv, [v (-7 : Int), v (2 : Int)], v (IntOps.tdiv (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.tdiv, [v (7 : Int), v (-2 : Int)], v (IntOps.tdiv (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.tdiv, [v (-7 : Int), v (-2 : Int)], v (IntOps.tdiv (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.tdiv, [v (7 : Int), v (0 : Int)], v (IntOps.tdiv (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.tdiv, [v (-7 : Int), v (0 : Int)], v (IntOps.tdiv (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.tdiv, [v (0 : Int), v (3 : Int)], v (IntOps.tdiv (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.tdiv, [v (6 : Int), v (3 : Int)], v (IntOps.tdiv (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.tdiv, [v (-6 : Int), v (3 : Int)], v (IntOps.tdiv (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.tdiv, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.tdiv (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.tdiv, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.tdiv (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.tmod, [v (7 : Int), v (2 : Int)], v (IntOps.tmod (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.tmod, [v (-7 : Int), v (2 : Int)], v (IntOps.tmod (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.tmod, [v (7 : Int), v (-2 : Int)], v (IntOps.tmod (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.tmod, [v (-7 : Int), v (-2 : Int)], v (IntOps.tmod (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.tmod, [v (7 : Int), v (0 : Int)], v (IntOps.tmod (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.tmod, [v (-7 : Int), v (0 : Int)], v (IntOps.tmod (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.tmod, [v (0 : Int), v (3 : Int)], v (IntOps.tmod (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.tmod, [v (6 : Int), v (3 : Int)], v (IntOps.tmod (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.tmod, [v (-6 : Int), v (3 : Int)], v (IntOps.tmod (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.tmod, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.tmod (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.tmod, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.tmod (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.fdiv, [v (7 : Int), v (2 : Int)], v (IntOps.fdiv (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.fdiv, [v (-7 : Int), v (2 : Int)], v (IntOps.fdiv (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.fdiv, [v (7 : Int), v (-2 : Int)], v (IntOps.fdiv (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.fdiv, [v (-7 : Int), v (-2 : Int)], v (IntOps.fdiv (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.fdiv, [v (7 : Int), v (0 : Int)], v (IntOps.fdiv (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.fdiv, [v (-7 : Int), v (0 : Int)], v (IntOps.fdiv (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.fdiv, [v (0 : Int), v (3 : Int)], v (IntOps.fdiv (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.fdiv, [v (6 : Int), v (3 : Int)], v (IntOps.fdiv (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.fdiv, [v (-6 : Int), v (3 : Int)], v (IntOps.fdiv (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.fdiv, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.fdiv (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.fdiv, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.fdiv (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.fmod, [v (7 : Int), v (2 : Int)], v (IntOps.fmod (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.fmod, [v (-7 : Int), v (2 : Int)], v (IntOps.fmod (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.fmod, [v (7 : Int), v (-2 : Int)], v (IntOps.fmod (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.fmod, [v (-7 : Int), v (-2 : Int)], v (IntOps.fmod (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.fmod, [v (7 : Int), v (0 : Int)], v (IntOps.fmod (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.fmod, [v (-7 : Int), v (0 : Int)], v (IntOps.fmod (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.fmod, [v (0 : Int), v (3 : Int)], v (IntOps.fmod (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.fmod, [v (6 : Int), v (3 : Int)], v (IntOps.fmod (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.fmod, [v (-6 : Int), v (3 : Int)], v (IntOps.fmod (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.fmod, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.fmod (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.fmod, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.fmod (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.lt, [v (7 : Int), v (2 : Int)], v (IntOps.lt (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.lt, [v (-7 : Int), v (2 : Int)], v (IntOps.lt (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.lt, [v (7 : Int), v (-2 : Int)], v (IntOps.lt (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.lt, [v (-7 : Int), v (-2 : Int)], v (IntOps.lt (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.lt, [v (7 : Int), v (0 : Int)], v (IntOps.lt (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.lt, [v (-7 : Int), v (0 : Int)], v (IntOps.lt (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.lt, [v (0 : Int), v (3 : Int)], v (IntOps.lt (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.lt, [v (6 : Int), v (3 : Int)], v (IntOps.lt (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.lt, [v (-6 : Int), v (3 : Int)], v (IntOps.lt (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.lt, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.lt (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.lt, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.lt (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.le, [v (7 : Int), v (2 : Int)], v (IntOps.le (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.le, [v (-7 : Int), v (2 : Int)], v (IntOps.le (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.le, [v (7 : Int), v (-2 : Int)], v (IntOps.le (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.le, [v (-7 : Int), v (-2 : Int)], v (IntOps.le (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.le, [v (7 : Int), v (0 : Int)], v (IntOps.le (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.le, [v (-7 : Int), v (0 : Int)], v (IntOps.le (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.le, [v (0 : Int), v (3 : Int)], v (IntOps.le (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.le, [v (6 : Int), v (3 : Int)], v (IntOps.le (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.le, [v (-6 : Int), v (3 : Int)], v (IntOps.le (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.le, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.le (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.le, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.le (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.eq, [v (7 : Int), v (2 : Int)], v (IntOps.eq (7 : Int) (2 : Int))⟩,
  ⟨``IntOps.eq, [v (-7 : Int), v (2 : Int)], v (IntOps.eq (-7 : Int) (2 : Int))⟩,
  ⟨``IntOps.eq, [v (7 : Int), v (-2 : Int)], v (IntOps.eq (7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.eq, [v (-7 : Int), v (-2 : Int)], v (IntOps.eq (-7 : Int) (-2 : Int))⟩,
  ⟨``IntOps.eq, [v (7 : Int), v (0 : Int)], v (IntOps.eq (7 : Int) (0 : Int))⟩,
  ⟨``IntOps.eq, [v (-7 : Int), v (0 : Int)], v (IntOps.eq (-7 : Int) (0 : Int))⟩,
  ⟨``IntOps.eq, [v (0 : Int), v (3 : Int)], v (IntOps.eq (0 : Int) (3 : Int))⟩,
  ⟨``IntOps.eq, [v (6 : Int), v (3 : Int)], v (IntOps.eq (6 : Int) (3 : Int))⟩,
  ⟨``IntOps.eq, [v (-6 : Int), v (3 : Int)], v (IntOps.eq (-6 : Int) (3 : Int))⟩,
  ⟨``IntOps.eq, [v (hugeInt : Int), v (-7 : Int)], v (IntOps.eq (hugeInt : Int) (-7 : Int))⟩,
  ⟨``IntOps.eq, [v (-hugeInt : Int), v (hugeInt : Int)], v (IntOps.eq (-hugeInt : Int) (hugeInt : Int))⟩,
  ⟨``IntOps.abs, [v (0 : Int)], v (IntOps.abs (0 : Int))⟩,
  ⟨``IntOps.abs, [v (5 : Int)], v (IntOps.abs (5 : Int))⟩,
  ⟨``IntOps.abs, [v (-5 : Int)], v (IntOps.abs (-5 : Int))⟩,
  ⟨``IntOps.abs, [v (hugeInt : Int)], v (IntOps.abs (hugeInt : Int))⟩,
  ⟨``IntOps.abs, [v (-hugeInt : Int)], v (IntOps.abs (-hugeInt : Int))⟩,
  ⟨``IntOps.toNat, [v (0 : Int)], v (IntOps.toNat (0 : Int))⟩,
  ⟨``IntOps.toNat, [v (5 : Int)], v (IntOps.toNat (5 : Int))⟩,
  ⟨``IntOps.toNat, [v (-5 : Int)], v (IntOps.toNat (-5 : Int))⟩,
  ⟨``IntOps.toNat, [v (hugeInt : Int)], v (IntOps.toNat (hugeInt : Int))⟩,
  ⟨``IntOps.toNat, [v (-hugeInt : Int)], v (IntOps.toNat (-hugeInt : Int))⟩,
  ⟨``IntOps.sign, [v (0 : Int)], v (IntOps.sign (0 : Int))⟩,
  ⟨``IntOps.sign, [v (5 : Int)], v (IntOps.sign (5 : Int))⟩,
  ⟨``IntOps.sign, [v (-5 : Int)], v (IntOps.sign (-5 : Int))⟩,
  ⟨``IntOps.sign, [v (hugeInt : Int)], v (IntOps.sign (hugeInt : Int))⟩,
  ⟨``IntOps.sign, [v (-hugeInt : Int)], v (IntOps.sign (-hugeInt : Int))⟩,
  ⟨``IntOps.split, [v (0 : Int)], v (IntOps.split (0 : Int))⟩,
  ⟨``IntOps.split, [v (5 : Int)], v (IntOps.split (5 : Int))⟩,
  ⟨``IntOps.split, [v (-5 : Int)], v (IntOps.split (-5 : Int))⟩,
  ⟨``IntOps.split, [v (hugeInt : Int)], v (IntOps.split (hugeInt : Int))⟩,
  ⟨``IntOps.split, [v (-hugeInt : Int)], v (IntOps.split (-hugeInt : Int))⟩,
  ⟨``IntOps.ofNat, [v 0], v (IntOps.ofNat 0)⟩,
  ⟨``IntOps.ofNat, [v 5], v (IntOps.ofNat 5)⟩,
  ⟨``IntOps.ofNat, [v 9], v (IntOps.ofNat 9)⟩,
  ⟨``IntOps.pow, [v (-3 : Int), v 0], v (IntOps.pow (-3) 0)⟩,
  ⟨``IntOps.pow, [v (-3 : Int), v 3], v (IntOps.pow (-3) 3)⟩,
  ⟨``IntOps.pow, [v (-2 : Int), v 100], v (IntOps.pow (-2) 100)⟩,
  ⟨``IntOps.pow, [v (0 : Int), v 0], v (IntOps.pow (0) 0)⟩,
  ⟨``IntOps.shiftRight, [v (-9 : Int), v 1], v (IntOps.shiftRight (-9) 1)⟩,
  ⟨``IntOps.shiftRight, [v (9 : Int), v 1], v (IntOps.shiftRight (9) 1)⟩,
  ⟨``IntOps.shiftRight, [v (-1 : Int), v 5], v (IntOps.shiftRight (-1) 5)⟩,
  ⟨``IntOps.shiftRight, [v (-hugeInt : Int), v 70], v (IntOps.shiftRight (-hugeInt) 70)⟩,
  ⟨``IntOps.minusFortyTwo, [], v IntOps.minusFortyTwo⟩,
  ⟨``IntOps.clamp, [v (-1 : Int), v (1 : Int), v (5 : Int)], v (IntOps.clamp (-1) (1) (5))⟩,
  ⟨``IntOps.clamp, [v (-1 : Int), v (1 : Int), v (-5 : Int)], v (IntOps.clamp (-1) (1) (-5))⟩,
  ⟨``IntOps.clamp, [v (-1 : Int), v (1 : Int), v (0 : Int)], v (IntOps.clamp (-1) (1) (0))⟩,
  ⟨``add, [v 2, v 3], v (add 2 3)⟩,
  ⟨``add, [v huge, v huge], v (add huge huge)⟩,
  ⟨``arith, [v 100, v 7], v (arith 100 7)⟩,
  ⟨``arith, [v 3, v 0], v (arith 3 0)⟩,
  ⟨``subSat, [v 3, v 5], v (subSat 3 5)⟩,
  ⟨``subSat, [v huge, v 1], v (subSat huge 1)⟩,
  ⟨``divZero, [v 42], v (divZero 42)⟩,
  ⟨``pow, [v 3, v 200], v (pow 3 200)⟩,
  ⟨``bits, [v 0b101101, v 0b011011], v (bits 0b101101 0b011011)⟩,
  ⟨``bits, [v huge, v 99], v (bits huge 99)⟩,
  ⟨``Text.parsedTwice, [v "41"], v (Text.parsedTwice "41")⟩,
  ⟨``Text.natLit, [v "1__2_"], v (Text.natLit "1__2_")⟩,
  ⟨``Text.natLit, [v "0007"], v (Text.natLit "0007")⟩,
  ⟨``Text.natLit, [v "12a"], v (Text.natLit "12a")⟩,
  ⟨``Text.natLit, [v "0x1f"], v (Text.natLit "0x1f")⟩,
  ⟨``Text.natLit, [v ""], v (Text.natLit "")⟩,
  ⟨``Text.natLit, [v "a.b1.2"], v (Text.natLit "a.b1.2")⟩,
  ⟨``gcdLog, [v 84, v 36], v (gcdLog 84 36)⟩,
  ⟨``powMod, [v 3, v 4, v 0], v (powMod 3 4 0)⟩,
  ⟨``powMod, [v 7, v 0, v 1], v (powMod 7 0 1)⟩,
  ⟨``powMod, [v (2^90+1), v (2^70), v (10^30)], v (powMod (2^90+1) (2^70) (10^30))⟩,
  ⟨``trailingZeros, [v 0, v (0 : Int)], v (trailingZeros 0 0)⟩,
  ⟨``trailingZeros, [v (3 * 2^80), v (-12 : Int)], v (trailingZeros (3 * 2^80) (-12))⟩,
  ⟨``gcdLog, [v 0, v 0], v (gcdLog 0 0)⟩,
  ⟨``lt, [v 2, v 3], v (lt 2 3)⟩,
  ⟨``lt, [v 3, v 3], v (lt 3 3)⟩,
  ⟨``eq, [v huge, v huge], v (eq huge huge)⟩,
  ⟨``sumSquares, [v 3, v huge], v (sumSquares 3 huge)⟩,
  ⟨``branch, [v 0], v (branch 0)⟩,
  ⟨``branch, [v 7], v (branch 7)⟩,
  ⟨``isEven, [v 10], v (isEven 10)⟩,
  ⟨``isEven, [v huge], v (isEven huge)⟩,
  ⟨``both, [v true, v false], v (both true false)⟩,
  ⟨``both, [v true, v true], v (both true true)⟩,
  ⟨``either, [v false, v true], v (either false true)⟩,
  ⟨``either, [v false, v false], v (either false false)⟩,
  ⟨``choose, [v true, v 1, v 2], v (choose true 1 2)⟩,
  ⟨``choose, [v false, v 1, v 2], v (choose false 1 2)⟩,
  ⟨``cmp, [v 3, v 3], v (cmp 3 3)⟩,
  ⟨``cmp, [v 4, v 4], v (cmp 4 4)⟩,
  ⟨``cmp, [v 4, v 3], v (cmp 4 3)⟩,
  ⟨``clamp, [v 10, v 20, v 5], v (clamp 10 20 5)⟩,
  ⟨``clamp, [v 10, v 20, v 25], v (clamp 10 20 25)⟩,
  ⟨``fib, [v 20], v (fib 20)⟩,
  ⟨``sumTo, [v 100000, v 0], v (sumTo 100000 0)⟩,
  ⟨``fibFast, [v 300], v (fibFast 300)⟩,
  ⟨``collatzSteps, [v 27, v 1000], v (collatzSteps 27 1000)⟩,
  ⟨``collatzSteps, [v 27, v 10], v (collatzSteps 27 10)⟩,
  ⟨``ackermann, [v 2, v 3], v (ackermann 2 3)⟩,
  ⟨``chain, [v 0, v 0], v (chain 0 0)⟩,
  ⟨``chain, [v 0, v 2], v (chain 0 2)⟩,
  ⟨``chain, [v 1, v 1], v (chain 1 1)⟩,
  ⟨``stepSum, [v 100000, v 0], v (stepSum 100000 0)⟩,
  ⟨``bigPlus, [v 1], v (bigPlus 1)⟩,
  ⟨``fib25Plus, [v 1], v (fib25Plus 1)⟩,
  ⟨``big, [], v big⟩,
  ⟨``isBigEven, [], v isBigEven⟩,
  ⟨``joined, [], v joined⟩,
  ⟨``Color.next, [v Color.blue], v (Color.next .blue)⟩,
  ⟨``Color.next, [v Color.red], v (Color.next .red)⟩,
  ⟨``Color.code, [v Color.green], v (Color.code .green)⟩,
  ⟨``Point.add, [v (Point.mk 1 2), v (Point.mk 30 40)], v (Point.add ⟨1, 2⟩ ⟨30, 40⟩)⟩,
  ⟨``Point.norm1, [v (Point.mk huge 2)], v (Point.norm1 ⟨huge, 2⟩)⟩,
  ⟨``Point.scale, [v 3, v (Point.mk 1 2)], v (Point.scale 3 ⟨1, 2⟩)⟩,
  ⟨``pair, [v 7], v (pair 7)⟩,
  ⟨``Shape.area, [v (Shape.rect 3 4)], v (Shape.area (.rect 3 4))⟩,
  ⟨``Shape.area, [v (Shape.circle 2)], v (Shape.area (.circle 2))⟩,
  ⟨``Shape.area, [v Shape.dot], v (Shape.area .dot)⟩,
  ⟨``Shape.grow, [v Shape.dot], v (Shape.grow .dot)⟩,
  ⟨``Shape.grow, [v (Shape.rect 1 1)], v (Shape.grow (.rect 1 1))⟩,
  ⟨``Tree.insert, [v Tree.leaf, v 5], v (Tree.insert .leaf 5)⟩,
  ⟨``Tree.insert, [v ((Tree.leaf.insert 5).insert 2), v 9], v (((Tree.leaf.insert 5).insert 2).insert 9)⟩,
  ⟨``Tree.sum, [v ((Tree.leaf.insert 5).insert 2)], v ((Tree.leaf.insert 5).insert 2).sum⟩,
  ⟨``Tree.depth, [v (((Tree.leaf.insert 1).insert 2).insert 3)], v (((Tree.leaf.insert 1).insert 2).insert 3).depth⟩,
  ⟨``firstAbove, [v 5], v (firstAbove 5)⟩,
  ⟨``firstAbove, [v 500], v (firstAbove 500)⟩,
  ⟨``flaggedScore, [v 9, v true], v (flaggedScore 9 true)⟩,
  ⟨``flaggedScore, [v 9, v false], v (flaggedScore 9 false)⟩,
  ⟨``toggledScore, [v 9, v true], v (toggledScore 9 true)⟩,
  ⟨``toggledScore, [v 9, v false], v (toggledScore 9 false)⟩,
  ⟨``addTwice, [v 5, v 1], v (addTwice 5 1)⟩,
  ⟨``composed, [v 4], v (composed 4)⟩,
  ⟨``partialCurried, [v 3], v (partialCurried 3)⟩,
  ⟨``gcdTwice, [v 12, v 18], v (gcdTwice 12 18)⟩,
  ⟨``doubleTree, [v ((Tree.leaf.insert 5).insert 2)], v (doubleTree ((Tree.leaf.insert 5).insert 2))⟩,
  ⟨``boolClosure, [v true, v 4], v (boolClosure true 4)⟩,
  ⟨``boolClosure, [v false, v 4], v (boolClosure false 4)⟩,
  ⟨``closureLoop, [v 1000, v 1], v (closureLoop 1000 1)⟩,
  ⟨``closureConst, [v 5], v (closureConst 5)⟩,
  ⟨``opApply, [v 6], v (opApply 6)⟩,
  ⟨``doubleAll, [v [1, 2, 3]], v (doubleAll [1, 2, 3])⟩,
  ⟨``evens, [v [1, 2, 3, 4, 5, 6]], v (evens [1, 2, 3, 4, 5, 6])⟩,
  ⟨``sumList, [v (List.range 1000)], v (sumList (List.range 1000))⟩,
  ⟨``rev, [v [3, 1, 2]], v (rev [3, 1, 2])⟩,
  ⟨``rev, [v ([] : List Nat)], v (rev [])⟩,
  ⟨``range, [v 5], v (range 5)⟩,
  ⟨``zipSum, [v [1, 2, 3], v [10, 20]], v (zipSum [1, 2, 3] [10, 20])⟩,
  ⟨``lengths, [v [[1], [], [1, 2, 3]]], v (lengths [[1], [], [1, 2, 3]])⟩,
  ⟨``maxOf, [v [3, 9, 2]], v (maxOf [3, 9, 2])⟩,
  ⟨``firstBig, [v [3, 11, 20]], v (firstBig [3, 11, 20])⟩,
  ⟨``firstBig, [v [3]], v (firstBig [3])⟩,
  ⟨``appendAll, [v [1, 2], v [3]], v (appendAll [1, 2] [3])⟩,
  ⟨``points, [v 4], v (points 4)⟩,
  ⟨``pipeline, [v 5], v (pipeline 5)⟩,
  ⟨``sortList, [v [5, 3, 8, 1, 4, 1]], v (sortList [5, 3, 8, 1, 4, 1])⟩,
  ⟨``pushTwice, [v 5], v (pushTwice 5)⟩,
  ⟨``zipSum, [v (List.range 3000), v (List.range 3000)], v (zipSum (List.range 3000) (List.range 3000))⟩
]

def coverageSamples : List Nat := [0, 1, 3, 7, 200, 255, 65535, 2 ^ 32 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64 + 5]

-- Not one function per extern: each width checks every UIntN extern at once.
def coverageCases : List Case :=
  (coverageSamples.flatMap fun a => (coverageSamples.zip [0.0, 3.7, -1.0, 1e30, 0.0 / 0.0, 255.9, 7.0, 1e19, -0.0, 65536.5, 2.0]).flatMap fun (b, f) => [
    ⟨``Coverage.u8, [v a, v b, v f], v (Coverage.u8 a b f)⟩,
    ⟨``Coverage.u16, [v a, v b, v f], v (Coverage.u16 a b f)⟩,
    ⟨``Coverage.u32, [v a, v b, v f], v (Coverage.u32 a b f)⟩,
    ⟨``Coverage.u64, [v a, v b, v f], v (Coverage.u64 a b f)⟩,
    ⟨``Coverage.usize, [v a, v b, v f], v (Coverage.usize a b f)⟩]) ++
  (([-6, -1, 0, 5, 2 ^ 70] : List Int).flatMap fun a => ([-3, 1, 7, -(2 ^ 65)] : List Int).map fun b =>
    ⟨``Coverage.ints, [v a, v b], v (Coverage.ints a b)⟩) ++
  ([0, 2, 3, 9].map fun i => ⟨``Coverage.bytes, [v [1, 2, 3], v i, v 255], v (Coverage.bytes [1, 2, 3] i 255)⟩) ++
  ([0, 1, 2, 5].map fun i => ⟨``Coverage.floats, [v [1.5, -0.0], v i, v 2.25], v (Coverage.floats [1.5, -0.0] i 2.25)⟩) ++
  ([0, 1, 2, 3, 40].map fun i => ⟨``Coverage.strings, [v "aé", v i], v (Coverage.strings "aé" i)⟩) ++
  ([0, 2 ^ 70].map fun n => ⟨``Coverage.refs, [v n], v (Coverage.refs n)⟩) ++
  ([("a", "b", 1), ("a", "b", 2), ("a", "c", 1), ("é", "é", 0)].map fun (a, b, n) =>
    ⟨``Coverage.names, [v a, v b, v n], v (Coverage.names a b n)⟩) ++
  ([(0, 0, [1, 2]), (3, 5, [1, 2, 3]), (2 ^ 70, 1, [4])].map fun (x, y, xs) =>
    ⟨``Coverage.twoCaptured, [v x, v y, v xs], v (Coverage.twoCaptured x y xs)⟩) ++
  [⟨``Coverage.platform, [], v Coverage.platform⟩]

-- Not fixed inputs: a seeded generator reaches combinations nobody lists by hand, and the seed reproduces them.
abbrev Rand := StateM StdGen

def below (n : Nat) : Rand Nat := modifyGet fun g => randNat g 0 (n - 1)
def pick {α : Type} [Inhabited α] (xs : List α) : Rand α := do return xs[← below xs.length]!

def genNat : Rand Nat := do
  match ← below 6 with
  | 0 => below 10
  | 1 => below 1000
  | 2 => pick [2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1]
  | 3 => do below (2 ^ (← below 200) + 1)
  | 4 => below (2 ^ 64)
  | _ => below 100000
def genInt : Rand Int := do
  let n ← genNat
  return if (← below 2) == 0 then n else -n
-- Not arbitrary sizes for shifts, exponents and lengths: a bignum there only exhausts memory.
def genSmall : Rand Nat := do if (← below 4) == 0 then pick [63, 64, 65, 128] else below 12
def alphabet : List Char := ['a', 'b', 'A', 'Z', '0', '7', ' ', ',', '-', '_', 'é', 'ß', '語', '🎉', '\n', '.', 'x', 'İ']
def genString : Rand String := do
  match ← below 6 with
  | 0 => return toString (← genInt)
  | 1 => return toString (← genNat) ++ (← pick ["", "_000", "x", " "])
  | _ =>
    let mut s := ""
    for _ in [0:← below 14] do s := s.push (← pick alphabet)
    return s
-- Not an unrelated second String: a separator taken from the first one makes `splitOn` and `replace` match.
def genPart (s : String) : Rand String := do
  if (← below 3) == 0 || s.isEmpty then genString else
  let a ← below (s.length + 1)
  return String.ofList ((s.toList.drop a).take ((← below 3) + 1))
def genList : Rand (List Nat) := do
  let range ← pick [3, 20, 1000]
  let mut xs := []
  for _ in [0:← below 15] do xs := (← below range) :: xs
  return xs
def genFloat : Rand Float := do
  match ← below 5 with
  | 0 => pick [0.0, -0.0, 1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0, 5e-324, 2.2250738585072014e-308, 1.7976931348623157e308, 0.5, 2.5, -2.5, 255.5, 1e19, 1.8446744073709552e19]
  | 1 => return Float.ofInt (← genInt)
  | _ => return Float.ofScientific (← below 10000000) ((← below 2) == 0) (← below 25) * (if (← below 2) == 0 then 1 else -1)

def randomCase : Rand Case := do
  match ← below 23 with
  | 0 => let (a, b, k) := (← genNat, ← genNat, ← genSmall); return ⟨``Lib.nats, [v a, v b, v k], v (Lib.nats a b k)⟩
  | 1 => let (a, b, k) := (← genInt, ← genInt, ← genSmall); return ⟨``Lib.ints, [v a, v b, v k], v (Lib.ints a b k)⟩
  | 2 | 3 =>
    let s ← genString
    let (t, k) := (← genPart s, ← genSmall)
    return ⟨``Lib.strings, [v s, v t, v k], v (Lib.strings s t k)⟩
  | 4 =>
    let c := Char.ofNat (← pick [← below 128, ← below 0x800, ← below 0x30000, (← pick alphabet).toNat])
    return ⟨``Lib.chars, [v c], v (Lib.chars c)⟩
  | 5 => let (xs, ys, k) := (← genList, ← genList, ← below 20); return ⟨``Lib.lists, [v xs, v ys, v k], v (Lib.lists xs ys k)⟩
  | 6 => let (xs, k) := ((← genList).toArray, ← below 18); return ⟨``Lib.arrays, [v xs, v k], v (Lib.arrays xs k)⟩
  | 7 =>
    let mut xs := #[]
    for _ in [0:← below 6] do xs := xs.push (← genString)
    let k ← below 7
    return ⟨``Lib.owned, [v xs, v k], v (Lib.owned xs k)⟩
  | 8 =>
    let (ks, vs, extra) := (← genList, ← genList, ← genList)
    let pairs := ks.zip vs
    return ⟨``Lib.maps, [v pairs, v (ks.take 3 ++ extra)], v (Lib.maps pairs (ks.take 3 ++ extra))⟩
  | 9 =>
    let mut pairs := []
    for _ in [0:← below 12] do pairs := (← genString, ← genNat) :: pairs
    let ks := pairs.map (·.1) |>.take 2
    let ks := ks ++ [← genString]
    return ⟨``Lib.strMaps, [v pairs, v ks], v (Lib.strMaps pairs ks)⟩
  | 10 | 11 => let (a, b) := (← genFloat, ← genFloat); return ⟨``Lib.floats, [v a, v b], v (Lib.floats a b)⟩
  | 12 => let (a, b, f) := (← genNat, ← genNat, ← genFloat); return ⟨``Coverage.u8, [v a, v b, v f], v (Coverage.u8 a b f)⟩
  | 13 => let (a, b, f) := (← genNat, ← genNat, ← genFloat); return ⟨``Coverage.u16, [v a, v b, v f], v (Coverage.u16 a b f)⟩
  | 14 => let (a, b, f) := (← genNat, ← genNat, ← genFloat); return ⟨``Coverage.u32, [v a, v b, v f], v (Coverage.u32 a b f)⟩
  | 15 => let (a, b, f) := (← genNat, ← genNat, ← genFloat); return ⟨``Coverage.u64, [v a, v b, v f], v (Coverage.u64 a b f)⟩
  | 16 => let (a, b, f) := (← genInt, ← genInt, ← genFloat); return ⟨``Signed.facts8, [v a, v b, v f], v (Signed.facts8 a b f)⟩
  | 17 => let (a, b, f) := (← genInt, ← genInt, ← genFloat); return ⟨``Signed.facts64, [v a, v b, v f], v (Signed.facts64 a b f)⟩
  | 18 => let (a, b) := (← genInt, ← genInt); return ⟨``Signed.arith32, [v a, v b], v (Signed.arith32 a b)⟩
  | 19 => let (a, b) := (← genInt, ← genInt); return ⟨``Signed.arith64, [v a, v b], v (Signed.arith64 a b)⟩
  | 20 | 21 =>
    let mut code := []
    for _ in [0:← below 60] do code := (← below 1000) :: code
    let (w, i, c) := (← pick [0, 1, 5, 12, 30, 120], ← below 6, ← below 9)
    return ⟨``Layout.render, [v code, v w, v i, v c], v (Layout.render code w i c)⟩
  | _ => let (a, b) := (← genInt, ← genInt); return ⟨``Signed.arith8, [v a, v b], v (Signed.arith8 a b)⟩

def libRoots : List Name := [``Lib.nats, ``Lib.ints, ``Lib.strings, ``Lib.chars, ``Lib.lists, ``Lib.arrays, ``Lib.owned, ``Lib.maps, ``Lib.strMaps, ``Lib.floats, ``Layout.render]

def randomCases (seed count : Nat) : List Case :=
  (List.range count |>.mapM fun _ => randomCase).run' (mkStdGen seed)

-- Not differential: these test the public layer, in public_test.rb.
def publicRoots : List Name :=
  [``Flagged.toggle, ``Meters.double, ``Segment.ofPoints, ``Segment.close, ``Segment.width, ``Pos.get, ``Shape.area, ``Pixel.swap, ``Shop.Account.deposit, ``Shop.inner.Tag.next, ``Order.total, ``Strings.Person.rename, ``Strings.controls,
   ``Variants.Expr.eval, ``Variants.Expr.double, ``Variants.Event.describe, ``Variants.Event.upper,
   ``Variants.firstQuit, ``Variants.Log.area, ``Variants.Rose.labels, ``Variants.Rose.leaf, ``Variants.Wrap.bump,
   ``Errors.parse, ``Errors.checked, ``Errors.half, ``Errors.sumAll, ``Errors.flag, ``Errors.nested, ``Errors.badError,
   ``Errors.validate, ``Errors.nothing, ``Aliases.next, ``Aliases.join, ``Aliases.find, ``Aliases.parse, ``Aliases.hidden, ``Aliases.rename, ``Aliases.build, ``Aliases.viaId, ``Aliases.takes,
   ``Floats.trig, ``Floats.logs, ``Floats.cube, ``Floats.power, ``Floats.Vec.scale, ``Floats.Vec.norm, ``Floats.halve, ``Floats.packedSum, ``Floats.packedOf, ``Floats.packedGrow, ``Floats.packedAt, ``Staff.Employee.raise, ``Staff.Employee.promote, ``Staff.Manager.demote, ``Staff.Counted.bump, ``Staff.Bounded.room, ``Staff.Lineup.push, ``Staff.Rung.up, ``ackermann, ``Linear.halve, ``rationalAdd, ``Ratios.tax, ``Ratios.shift, ``Ratios.huge, ``Ratios.slow, ``Ratios.positive, ``Ratios.twice, ``Ratios.total, ``Ratios.tally, ``Ratios.Item.total, ``Dates.Plan.renew, ``Dates.Plan.same, ``Dates.shift, ``Dates.between, ``Dates.facts, ``Dates.parse, ``Dates.latest, ``Dates.tally, ``Dates.weekday, ``Dates.Session.expired, ``Dates.Session.touch, ``Dates.nanos, ``Dates.ofNanos, ``Dates.day, ``Dates.now, ``Singles.math, ``Singles.power, ``Singles.mean, ``Singles.widen, ``Singles.Sample.boost, ``Kept.Sheet.bump, ``Kept.Sheet.same, ``Kept.Entry.stamp, ``Kept.Log.same, ``Kept.Rows.add, ``Kept.Stock.same, ``Kept.Plan.finish, ``Kept.Path.flip, ``Kept.Path.rest, ``Kept.Quote.trim, ``Kept.Quote.source, ``Kept.Initial.bump, ``Kept.Label.shout, ``Kept.loud, ``Kept.firstOf, ``Kept.sizes,
   ``Fins.next, ``Fins.pick, ``Fins.later, ``Fins.computed, ``Fins.all, ``Fins.last, ``Fins.Slot.shift, ``Fins.empty,
   ``Fins.at_, ``Fins.item, ``Fins.window, ``Fins.positive, ``Fins.same,
   ``BitVecs.bump, ``BitVecs.wide, ``BitVecs.empty,
   ``Params.price, ``Params.kinds, ``Params.numbered, ``Imports.add, ``Imports.name, ``Imports.tags, ``Imports.step,
   ``Slices.trimmed, ``Slices.size, ``Slices.dropTwo, ``Slices.afterPrefix, ``Slices.parts,
   ``Vectors.sum, ``Vectors.make, ``Vectors.push, ``Vectors.swap, ``Vectors.Seg.width, ``Vectors.first, ``Vectors.rows, ``Vectors.sized,
   ``Vectors.rev, ``Vectors.zip, ``Vectors.grow, ``Vectors.maybe, ``Vectors.indexes, ``Vectors.reader, ``Vectors.flip, ``Vectors.flipSome, ``Vectors.ones, ``Vectors.twos, ``Vectors.maybeRow, ``Vectors.maybeAt, ``Vectors.allRows,
   ``Bytes.join, ``Bytes.size, ``Bytes.utf8, ``Bytes.Packet.grow, ``Bytes.chunks, ``Effects.hello, ``Effects.count, ``Effects.checked, ``Effects.counter, ``Effects.elapsed, ``Effects.parse, ``Effects.echo, ``Effects.report, ``Effects.viaAlias, ``Effects.bytes, ``Effects.missing,
   ``Files.roundTrip, ``Files.append, ``Files.info, ``Files.read, ``Files.readOr, ``Files.binary, ``Files.create, ``Files.tree, ``Files.env, ``Files.cwd, ``Files.joined, ``Files.nap, ``Files.misuse, ``Files.say, ``Files.quit, ``Fixture.sleep, ``Fixture.exit, ``Fixture.shadowed, ``Fixture.climb, ``Fixture.format,
   ``Signed.Delta.flip, ``Signed.clamp, ``Signed.widen, ``Thunks.unforced, ``Generics.Box.get, ``Generics.Box.wrap, ``Generics.Box.map, ``Generics.Box.flag, ``Generics.Box.nested, ``Generics.Box.items, ``Generics.Pair.swap, ``Generics.Pair.all, ``Generics.Crate.total, ``Generics.Shelf.grow,
   ``Generics.Tree.insert, ``Generics.Tree.items, ``Generics.Tree.build, ``Generics.Tree.shout, ``Generics.Tree.nested, ``Generics.Tree.bytes, ``Generics.Rose.sum, ``Generics.Rose.upper, ``Generics.Expr.eval, ``Generics.Arg.eval, ``Generics.Arg.sample, ``Generics.half, ``Generics.Outcome.count, ``Generics.Mixed.next, ``Generics.Phantom.flip, ``Generics.Wrapped.show, ``Generics.Garden.grow,
   ``Proofs.noncomputableCheck, ``Proofs.long, ``Proofs.pred, ``Proofs.name, ``Proofs.sorted, ``Proofs.mk, ``Proofs.total, ``Proofs.both, ``Proofs.atIdx, ``Proofs.span, ``Proofs.ratio, ``Proofs.firstOf, ``Proofs.noCheck, ``Proofs.hidden, ``Proofs.undecidable, ``Proofs.Stock.take, ``Proofs.Range.width, ``Proofs.Range.unit, ``Proofs.Token.size, ``Proofs.Opaque.get,
   ``Errors.units, ``Errors.maybeUnit, ``Errors.Marked.check, ``Errors.mustBeSmall,
   ``Tuples.swap, ``Tuples.rotate, ``Tuples.leftNested, ``Tuples.minMax, ``Tuples.total, ``Tuples.zipped, ``Tuples.mixed, ``Tuples.middle,
   ``Tuples.Span.width, ``Tuples.Span.shift,
   ``Enums.Level.raise, ``Enums.rank, ``Enums.order, ``Enums.flip, ``Enums.tops, ``Enums.maybe, ``Enums.Task.escalate, ``Enums.Odd.id, ``Enums.Only.same, ``Enums.Only.pick,
   ``Containers.orZero, ``Containers.find, ``Containers.flag, ``Containers.bump, ``Containers.shout, ``Containers.letters,
   ``Containers.firsts, ``Containers.maybeAll, ``Containers.pushTwice, ``Containers.shift, ``Containers.nested,
   ``Containers.Basket.add, ``Containers.Basket.total,
   ``Defaults.short, ``Defaults.deep, ``Defaults.bushy, ``Defaults.search, ``Defaults.searchByLean, ``Defaults.Rule.size, ``Defaults.nat, ``Defaults.computed, ``Defaults.int, ``Defaults.bool, ``Defaults.wrapped, ``Defaults.middle, ``Defaults.limit, ``Defaults.hint, ``Defaults.lengths, ``Defaults.quotaCap,
   ``Defaults.dependent, ``Defaults.succ, ``Defaults.text, ``Defaults.tricky, ``Defaults.joined, ``Defaults.Stock.cost, ``Defaults.Cart.pay, ``Defaults.Cart.bump, ``Defaults.extra, ``Account.charge,
   ``Init.useCounter, ``Init.table, ``Init.bump, ``Init.useMode, ``Init.roll, ``Init.seeded,
   ``Init.useSlow, ``Init.useOff, ``Init.runCount, ``Init.forced, ``Init.brittle,
   ``Tasks.jobs, ``Tasks.failing, ``Tasks.mapped,
   ``Hashes.Blank.size, ``Hashes.spread, ``Hashes.count, ``Hashes.total, ``Hashes.bump, ``Hashes.shrink, ``Hashes.order, ``Hashes.names, ``Hashes.restock, ``Hashes.discard, ``Hashes.tags, ``Hashes.negative, ``Hashes.held, ``Hashes.sorted, ``Hashes.grid, ``Hashes.nested, ``Hashes.Inv.add, ``Hashes.lookup, ``Hashes.zeros, ``Hashes.signs, ``Hashes.digits, ``Hashes.byLast, ``Hashes.eighths, ``Hashes.totalPlus, ``Hashes.sized, ``Hashes.neverTotal, ``Hashes.charTotal, ``Hashes.maybeTotal, ``Hashes.bytesTotal, ``Hashes.Shadow.size,
   ``Sets.Labels.join, ``Sets.sorted, ``Sets.listed, ``Sets.longest, ``Sets.size, ``Sets.add, ``Sets.ofList, ``Sets.same, ``Sets.shrink, ``Sets.order, ``Sets.eighths, ``Sets.has, ``Sets.Tags.count, ``Sets.nested,
   ``Fixture.pay, ``Fixture.settle, ``Docs.distance, ``Docs.goal, ``Docs.metres, ``Docs.label, ``Coverage.traced, ``Coverage.tasks, ``Coverage.handles, ``Coverage.paths, ``Coverage.pid, ``Coverage.streams, ``Coverage.notEmpty]

def main : IO Unit := do
  let cases := cases ++ textCases ++ ownedCases ++ ratCases ++ dateCases ++ linearCases ++ mapCases ++ bucketCases ++ floatCases ++ singleCases ++ nativeCases ++ internalCases ++ layoutCases ++ thunkCases ++ byteCases ++ signedCases ++ bitVecCases ++ signedFloatCases ++ derivedCases ++ taskCases ++ coverageCases
  let seed := (← IO.getEnv "LYDITE_SEED").bind String.toNat? |>.getD 1
  let count := (← IO.getEnv "LYDITE_RANDOM").bind String.toNat? |>.getD 400
  let cases := cases ++ randomCases seed count
  -- Not every root from the cases alone: with LYDITE_RANDOM=0 the Lib functions would drop out and change the compiled fixture.
  let roots := (cases.map (·.fn) ++ libRoots ++ publicRoots).eraseDups
  IO.println s!"\{\"roots\":{jsonList (roots.map (jsonStr ·.toString))},\"cases\":[\n{",\n".intercalate (cases.map Case.toJson)}\n]}"
