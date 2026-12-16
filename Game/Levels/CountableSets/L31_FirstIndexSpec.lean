import Game.Topics.CountableSets

open Set
open scoped Classical

World "CountableSets"
Level 31
Title "最初の番号に対応する値"

Introduction "
同じ値が何度も現れる列挙から単射を作るには、各値が最初に現れる番号を選びます。値の存在と最小性を区別しましょう。

ここで示すのは `e (TextII.firstIndex e he a) = a` です。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 最初の番号に対応する値。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) : e (TextII.firstIndex e he a) = a := by
  Hint (strict := true) "最初の番号をNat.findに展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.firstIndex`"
  unfold TextII.firstIndex
  Hint (strict := true) "最小の番号も指定された値を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`exact Nat.find_spec ({he} {a})`"
  exact Nat.find_spec (he a)

NewDefinition TextII.firstIndex
NewTheorem Nat.find_spec TextII.pairsCountablyInfinite

Conclusion "
### 証明を振り返る
値 y が列挙に登場するなら、その最初の番号も y を与える番号の一つです。番号をもう一度列挙写像に入れれば y が復元されます。
"
