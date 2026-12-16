import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 32
Title "順序を保つ全射は最小元を最小元に送る"

Introduction "順序を保つ全射は最小元を最小元に送る。定義と既習の定理を一つずつ使いましょう。"

/-- 順序を保つ全射は最小元を最小元に送る。 -/
Statement {α β : Type*} [Preorder α] [Preorder β] (f : α → β) (hm : Monotone f) (hs : Function.Surjective f) (a : α) (ha : ∀ x : α, a ≤ x) (y : β) : f a ≤ y := by
  Hint "全射性から終域の元の原像を取ります。"
  Hint (hidden := true) "入力例：`rcases hs y with ⟨x, hx⟩`。変数名は画面に合わせてください。"
  rcases hs y with ⟨x, hx⟩
  Hint (strict := true) "原像は最小元以上です。"
  Hint (hidden := true) "入力例：`have hax : a ≤ x := ha x`。変数名は画面に合わせてください。"
  have hax : a ≤ x := ha x
  Hint (strict := true) "順序保存を利用します。"
  Hint (hidden := true) "入力例：`have hfx : f a ≤ f x := hm hax`。変数名は画面に合わせてください。"
  have hfx : f a ≤ f x := hm hax
  Hint "原像の性質で書き換えます。"
  Hint (hidden := true) "入力例：`rw [hx] at hfx`。変数名は画面に合わせてください。"
  rw [hx] at hfx
  Hint "求める不等式です。"
  Hint (hidden := true) "入力例：`exact hfx`。変数名は画面に合わせてください。"
  exact hfx

NewTheorem TextII.posOneLeast

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 全射性から終域の元の原像を取ります。 Lean：`rcases hs y with ⟨x, hx⟩`\n2. 後で利用する中間結果を証明する。 原像は最小元以上です。 Lean：`have hax : a ≤ x := ha x`\n3. 後で利用する中間結果を証明する。 順序保存を利用します。 Lean：`have hfx : f a ≤ f x := hm hax`\n4. 等式または同値を用いて書き換える。 原像の性質で書き換えます。 Lean：`rw [hx] at hfx`\n5. 得られた証明を現在の結論に適用する。 求める不等式です。 Lean：`exact hfx`"
