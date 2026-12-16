import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 1
Title "合成写像の値の復習"

Introduction "合成は最初に f、次に g を適用します。型の対応にも注意しましょう。"

/-- 合成写像の値の復習。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (a : α) : (g ∘ f) a = g (f a) := by
  Hint "合成の定義そのものなので  を使います。"
  Hint (hidden := true) "合成の定義そのものなので `rfl` を使います。"
  rfl


Conclusion "合成の記号と適用順序を確認しました。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 Lean：`rfl`"
