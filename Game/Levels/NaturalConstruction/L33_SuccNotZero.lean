import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 33
Title "Peanoの性質：後者は0にならない"

Introduction "
後者の等式から元の等式を導きます。元が異なると仮定したまま、どちらの元も相手の後者に入るという条件を使ってみましょう。

途中で `E x (s x)` が分かると、どの条件に使えるでしょうか。
"

/-- Peanoの性質：後者は0にならない。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : s x ≠ z := by
  Hint (strict := true) "後者が0に等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "集合自身は後者に属します。途中で使う `{E} {x} ({s} {x})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hx : {E} {x} ({s} {x}) := TextII.selfMemSucc {E} {s} {hs} {x}`"
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  Hint (strict := true) "後者を0に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h}] at {hx}`"
  rw [h] at hx
  Hint (strict := true) "0には元がないため矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hz} {x} {hx}`"
  exact hz x hx

NewTheorem TextII.natSuccessor

Conclusion "
### 証明を振り返る
x の後者には必ず x が属します。一方 0 には元がないため、どの x の後者も 0 とは異なります。
"
