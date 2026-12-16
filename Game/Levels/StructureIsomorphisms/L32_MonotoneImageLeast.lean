import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 32
Title "順序を保つ全射は最小元を最小元に送る"

Introduction "
最小元の存在は順序を保つ全射で引き継がれます。正の自然数には最小元があり、整数にはないという違いを使います。

途中で `a ≤ x` が分かると、どの条件に使えるでしょうか。
"

/-- 順序を保つ全射は最小元を最小元に送る。 -/
Statement {α β : Type*} [Preorder α] [Preorder β] (f : α → β) (hm : Monotone f) (hs : Function.Surjective f) (a : α) (ha : ∀ x : α, a ≤ x) (y : β) : f a ≤ y := by
  Hint (strict := true) "全射性から終域の元の原像を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hs} {y} with ⟨x, hx⟩`"
  rcases hs y with ⟨x, hx⟩
  Hint (strict := true) "原像は最小元以上です。途中で使う `{a} ≤ {x}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hax : {a} ≤ {x} := {ha} {x}`"
  have hax : a ≤ x := ha x
  Hint (strict := true) "順序保存を利用します。途中で使う `{f} {a} ≤ {f} {x}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hfx : {f} {a} ≤ {f} {x} := {hm} {hax}`"
  have hfx : f a ≤ f x := hm hax
  Hint (strict := true) "原像の性質で書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hx}] at {hfx}`"
  rw [hx] at hfx
  Hint (strict := true) "目標は `{f} {a} ≤ {y}` です。求める不等式です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hfx}`"
  exact hfx

NewTheorem TextII.posOneLeast

Conclusion "
### 証明を振り返る
終域の任意の元を全射性で f x と書きます。最小元 a に対する a ≤ x を写せば f a ≤ f x なので、f a は終域の最小元です。
"
