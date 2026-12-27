import Game.Doc.CoreObjects
import Game.Topics.ChoiceAxiom

open Set
open scoped Classical

World "ChoiceAxiom"
Level 13
Title "自然数の非空部分集合には最小元がある"

Introduction "
候補がすべて自然数なら、どんな非空集合にも使える選び方があるでしょうか。

`TextII.HasLeastMembers r` は、空でないどの部分集合にも最小元があるという条件です。全順序がこれを満たすとき、整列順序と呼びます。自然数の通常の順序で確かめましょう。
"

/-- 自然数の非空部分集合には最小元がある。 -/
Statement : TextII.HasLeastMembers (fun a b : ℕ => a ≤ b) := by
  Hint "集合と、そこに少なくとも一つ元があるという証明を受け取ります。"
  Hint (hidden := true) "入力例　`intro S hS`"
  intro S hS
  Hint "`Nat.find` で候補を、`Nat.find_spec` でその所属を与え、最小性を残しましょう。"
  Hint (hidden := true) "入力例　`refine ⟨Nat.find {hS}, Nat.find_spec {hS}, ?_⟩`"
  refine ⟨Nat.find hS, Nat.find_spec hS, ?_⟩
  Hint "最小性を調べるため、`{S}` の比較相手を一つ取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "`Nat.find_min'` に非空性と比較相手の所属を渡します。"
  Hint (hidden := true) "入力例　`exact Nat.find_min' {hS} {hx}`"
  exact Nat.find_min' hS hx

NewDefinition TextII.HasLeastMembers Nat.find
NewTheorem TextII.natHasLeast
DisabledTheorem TextII.natHasLeast

Conclusion "
### 証明を振り返る
`Nat.find hS` が返すのは、`S` に属する最小の自然数です。任意の集合について所属を計算できるとは限らないので、この証明では `Nat.find` に必要な判定を古典論理で与えました。自然数の最小元の存在は、集合論では選択公理なしで示せます。
"
