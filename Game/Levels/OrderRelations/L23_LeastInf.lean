import Game.Topics.OrderRelations

World "OrderRelations"
Level 23
Title "最小元なら下限"

Introduction "上限に関する定理の双対です。"

/-- 最小元なら下限。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.LeastIn R B m) : TextII.InfIn R B m := by
  Hint "下界性と最大性に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "最小元は下界です。"
  Hint (hidden := true) "入力例：`exact hm.2`。変数名は画面に合わせてください。"
  exact hm.2
  Hint "任意の下界を取ります。"
  Hint (hidden := true) "入力例：`intro l hl`。変数名は画面に合わせてください。"
  intro l hl
  Hint "最小元は集合の元なので任意の下界以上です。"
  Hint (hidden := true) "入力例：`exact hl m hm.1`。変数名は画面に合わせてください。"
  exact hl m hm.1

NewTheorem TextII.supMemGreatest

Conclusion "最小元なら下限でもあります。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 下界性と最大性に分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 最小元は下界です。 Lean：`exact hm.2`\n3. 仮定を置くか、任意の対象を固定する。 任意の下界を取ります。 Lean：`intro l hl`\n4. 得られた証明を現在の結論に適用する。 最小元は集合の元なので任意の下界以上です。 Lean：`exact hl m hm.1`"
