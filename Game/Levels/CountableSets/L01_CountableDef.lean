import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 1
Title "可算性の定義"

Introduction "教科書の可算は高々可算の意味です。Lean の自然数は0始まりです。"

/-- 可算性の定義。 -/
Statement (α : Type*) : Countable α ↔ ∃ f : α → ℕ, Function.Injective f := by
  Hint "可算性を自然数への単射の存在に読み替える定理を適用します。"
  Hint (hidden := true) "入力例：`exact countable_iff_exists_injective α`。変数名は画面に合わせてください。"
  exact countable_iff_exists_injective α

NewDefinition Countable
NewTheorem countable_iff_exists_injective

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 可算性を自然数への単射の存在に読み替える定理を適用します。 Lean：`exact countable_iff_exists_injective α`"
