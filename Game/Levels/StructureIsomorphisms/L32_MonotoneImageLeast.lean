import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 32
Title "順序を保つ全射は最小元を最小元に送る"

Introduction "
第31問の最小元を順序を保つ全射で送ると、行き先でも最小元になるでしょうか。

一般の前順序で考えます。`ha` は、出発側の任意の元 `x` について `a ≤ x` を与えます。
"

/-- 順序を保つ全射は最小元を最小元に送る。 -/
Statement {α β : Type*} [Preorder α] [Preorder β] (f : α → β) (hm : Monotone f) (hs : Function.Surjective f) (a : α) (ha : ∀ x : α, a ≤ x) (y : β) : f a ≤ y := by
  Hint (strict := true) "終域で比較したい元を、全射性を使って像で表しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hs} {y} with ⟨x, hx⟩`"
  rcases hs y with ⟨x, hx⟩
  Hint (strict := true) "原像と最小元の間には、どんな比較が成り立ちますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hax : {a} ≤ {x} := {ha} {x}`"
  have hax : a ≤ x := ha x
  Hint (strict := true) "その比較に順序の保存を使い、像の間の不等式を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hfx : {f} {a} ≤ {f} {x} := {hm} {hax}`"
  have hfx : f a ≤ f x := hm hax
  Hint "原像の像を、最初に選んだ終域の元に置き換えましょう。"
  Hint (hidden := true) "入力例　`rw [{hx}] at {hfx}`"
  rw [hx] at hfx
  Hint "これで最小元の像と任意の元を比較できました。"
  Hint (hidden := true) "入力例　`exact {hfx}`"
  exact hfx

NewTheorem TextII.posOneLeast

Conclusion "
### 証明を振り返る
終域の任意の `y` を `f x` と書けば、`a ≤ x` から `f a ≤ f x = y` です。全射性があるため、この比較は像の外に元を残さず、終域全体で成り立ちます。
"
