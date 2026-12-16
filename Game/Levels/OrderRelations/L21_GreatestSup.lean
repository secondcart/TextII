import Game.Topics.OrderRelations

World "OrderRelations"
Level 21
Title "最大元なら上限"

Introduction "最大元なら上限です。この含意には実は半順序性の仮定さえ不要です。"

/-- 最大元なら上限。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.GreatestIn R B m) : TextII.SupIn R B m := by
  Hint "上界性と最小性に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "最大元はすべての元以上にあります。"
  Hint (hidden := true) "入力例：`exact hm.2`。変数名は画面に合わせてください。"
  exact hm.2
  Hint "任意の上界 u を取ります。"
  Hint (hidden := true) "入力例：`intro u hu`。変数名は画面に合わせてください。"
  intro u hu
  Hint "m が集合の元であるため上界 u は m 以上です。"
  Hint (hidden := true) "入力例：`exact hu m hm.1`。変数名は画面に合わせてください。"
  exact hu m hm.1

NewTheorem TextII.infUnique

Conclusion "最大元の所属条件が重要です。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 上界性と最小性に分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 最大元はすべての元以上にあります。 Lean：`exact hm.2`\n3. 仮定を置くか、任意の対象を固定する。 任意の上界 u を取ります。 Lean：`intro u hu`\n4. 得られた証明を現在の結論に適用する。 m が集合の元であるため上界 u は m 以上です。 Lean：`exact hu m hm.1`"
