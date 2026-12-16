import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 35
Title "Dedekind無限なら無限"

Introduction "Dedekind無限とは自分自身の真部分集合と全単射が存在することです。逆方向は選択に関する問題を含むので今回は証明しません。既存の Infinite.of_injective_to_set を使用し、公理依存性の検証は別途必要です。"

/-- Dedekind無限なら無限。 -/
Statement {α : Type*} (S : Set α) (hS : S ≠ Set.univ) (e : α ≃ S) : Infinite α := by
  Hint "全単射から単射性を取り出して無限性の定理を適用します。"
  Hint (hidden := true) "入力例：`exact Infinite.of_injective_to_set hS e.injective`。変数名は画面に合わせてください。"
  exact Infinite.of_injective_to_set hS e.injective

NewTheorem TextII.evensProper Infinite.of_injective_to_set

Conclusion "Dedekind無限集合は無限集合です。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 全単射から単射性を取り出して無限性の定理を適用します。 Lean：`exact Infinite.of_injective_to_set hS e.injective`"
