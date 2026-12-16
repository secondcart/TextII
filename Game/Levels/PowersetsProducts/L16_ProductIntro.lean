import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 16
Title "直積への所属を証明する"

Introduction "第一成分が A に属し、第二成分が B に属するとき、順序対は直積の元です。"

/-- 直積への所属を証明する。表示された命題を証明してください。 -/
Statement {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ Set.prod A B := by
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change` で直積の所属を連言に変換します。"
  change a ∈ A ∧ b ∈ B
  Hint "両成分の所属をそれぞれ示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "第一成分の所属は仮定 ha です。"
  Hint (hidden := true) "入力例：`exact ha`。変数名は画面に合わせてください。"
  exact ha
  Hint "第二成分の所属は仮定 hb です。"
  Hint (hidden := true) "入力例：`exact hb`。変数名は画面に合わせてください。"
  exact hb

Conclusion "直積への所属は二つの条件を同時に満たすことです。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 Lean：`change a ∈ A ∧ b ∈ B`\n2. 結論を構成する条件を個別に示す。 両成分の所属をそれぞれ示します。 Lean：`constructor`\n3. 得られた証明を現在の結論に適用する。 第一成分の所属は仮定 ha です。 Lean：`exact ha`\n4. 得られた証明を現在の結論に適用する。 第二成分の所属は仮定 hb です。 Lean：`exact hb`"
