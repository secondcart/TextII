import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 21
Title "濃度には最大のものがない"

Introduction "
任意の型 α より濃度が真に大きい型が、同じ宇宙レベルに存在します。宇宙レベルと濃度は異なる概念です。
"

/-- 濃度には最大のものがない。 -/
Statement (α : Type cantorU) : ∃ β : Type cantorU, TextII.SizeLT α β := by
  Hint (strict := true) "同じ宇宙レベルにある Set {α} を証人に選び、一般定理を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨Set {α}, TextII.cantorStrict {α}⟩`"
  exact ⟨Set α, TextII.cantorStrict α⟩

NewTheorem TextII.cantorNoGreatestSize

Conclusion "
### 証明を振り返る
どんな集合を最大の候補にしても、その冪集合はさらに大きい濃度を持ちます。候補自身から反例が作れることがポイントです。
"
