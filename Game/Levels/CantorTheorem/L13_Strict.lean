import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 13
Title "定理21.1：Cantorの定理"

Introduction "濃度が真に小さいことは、単射の存在と全単射の不存在の二つを意味します。第18ワールドの SizeLT を再利用します。"

/-- 定理21.1：Cantorの定理。 -/
Statement (α : Type*) : TextII.SizeLT α (Set α) := by
  Hint "狭義不等式の二つの条件を示します。"
  constructor
  Hint "単射の存在を証明済みです。"
  exact TextII.cantorSizeLE α
  Hint "全単射の不存在を証明済みです。"
  exact TextII.cantorNoEquiv α

NewTheorem TextII.cantorSizeLE TextII.cantorNoEquiv

Conclusion "Cantorの定理が完成しました。Mathlibの既存のCantorの定理は使っていません。"
