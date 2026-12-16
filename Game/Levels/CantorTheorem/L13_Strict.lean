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
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "単射の存在を証明済みです。"
  Hint (hidden := true) "入力例：`exact TextII.cantorSizeLE α`。変数名は画面に合わせてください。"
  exact TextII.cantorSizeLE α
  Hint "全単射の不存在を証明済みです。"
  Hint (hidden := true) "入力例：`exact TextII.cantorNoEquiv α`。変数名は画面に合わせてください。"
  exact TextII.cantorNoEquiv α

NewTheorem TextII.cantorSizeLE TextII.cantorNoEquiv

Conclusion "Cantorの定理が完成しました。Mathlibの既存のCantorの定理は使っていません。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 狭義不等式の二つの条件を示します。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 単射の存在を証明済みです。 Lean：`exact TextII.cantorSizeLE α`\n3. 得られた証明を現在の結論に適用する。 全単射の不存在を証明済みです。 Lean：`exact TextII.cantorNoEquiv α`"
