import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 32
Title "順序を保つ全射は最小元を最小元に送る"

Introduction "順序を保つ全射は最小元を最小元に送る。定義と既習の定理を一つずつ使いましょう。"

/-- 順序を保つ全射は最小元を最小元に送る。 -/
Statement {α β : Type*} [Preorder α] [Preorder β] (f : α → β) (hm : Monotone f) (hs : Function.Surjective f) (a : α) (ha : ∀ x : α, a ≤ x) (y : β) : f a ≤ y := by
  Hint "全射性から終域の元の原像を取ります。"
  rcases hs y with ⟨x, hx⟩
  Hint "原像は最小元以上です。"
  have hax : a ≤ x := ha x
  Hint "順序保存を利用します。"
  have hfx : f a ≤ f x := hm hax
  Hint "原像の性質で書き換えます。"
  rw [hx] at hfx
  Hint "求める不等式です。"
  exact hfx

NewTheorem TextII.posOneLeast

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
