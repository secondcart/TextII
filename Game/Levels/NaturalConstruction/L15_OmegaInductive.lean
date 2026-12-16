import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 15
Title "ω 自身は帰納的集合"

Introduction "ω 自身は帰納的集合。仮定と証明目標を確認しましょう。"

/-- ω 自身は帰納的集合。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) : TextII.IsInductiveSet z s (TextII.omegaOf z s I) := by
  Hint "0の所属と後者への閉性を示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "0の所属は証明済みです。"
  Hint (hidden := true) "入力例：`exact TextII.omegaZero z s I`。変数名は画面に合わせてください。"
  exact TextII.omegaZero z s I
  Hint "任意の ω の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "後者についての閉性を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.omegaSucc z s I x hx`。変数名は画面に合わせてください。"
  exact TextII.omegaSucc z s I x hx

NewTheorem TextII.omegaSucc

Conclusion "ω 自身は帰納的集合を証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 0の所属と後者への閉性を示します。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 0の所属は証明済みです。 Lean：`exact TextII.omegaZero z s I`\n3. 仮定を置くか、任意の対象を固定する。 任意の ω の元を取ります。 Lean：`intro x hx`\n4. 得られた証明を現在の結論に適用する。 後者についての閉性を適用します。 Lean：`exact TextII.omegaSucc z s I x hx`"
