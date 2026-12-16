import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 21
Title "濃度には最大のものがない"

Introduction "任意の型 α より濃度が真に大きい型が、同じ宇宙レベルに存在します。宇宙レベルと濃度は異なる概念です。"

/-- 濃度には最大のものがない。 -/
Statement (α : Type cantorU) : ∃ β : Type cantorU, TextII.SizeLT α β := by
  Hint "同じ宇宙レベルにある Set α を証人に選び、一般定理を適用します。"
  Hint (hidden := true) "入力例：`exact ⟨Set α, TextII.cantorStrict α⟩`。変数名は画面に合わせてください。"
  exact ⟨Set α, TextII.cantorStrict α⟩

NewTheorem TextII.cantorNoGreatestSize

Conclusion "濃度には最大のものがないを確認しました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 同じ宇宙レベルにある Set α を証人に選び、一般定理を適用します。 Lean：`exact ⟨Set α, TextII.cantorStrict α⟩`"
