import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 21
Title "部分集合であることと元でないことは両立する"

Introduction "部分集合であることと元でないことは両立する。仮定と目標の意味を一つずつ確かめましょう。"

/-- 部分集合であることと元でないことは両立する。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A ∧ ¬ E R A := by
  Hint "部分集合であることと元でないことを別々に示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "補充演習Aを適用します。"
  Hint (hidden := true) "入力例：`exact TextII.boundedRussellSubset E A R hR`。変数名は画面に合わせてください。"
  exact TextII.boundedRussellSubset E A R hR
  Hint "演習22.1(2)を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.boundedRussellNotMem E A R hR`。変数名は画面に合わせてください。"
  exact TextII.boundedRussellNotMem E A R hR

NewTheorem TextII.boundedRussellSubset TextII.boundedRussellNotMem

Conclusion "部分集合であることと元でないことは両立するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 部分集合であることと元でないことを別々に示します。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 補充演習Aを適用します。 Lean：`exact TextII.boundedRussellSubset E A R hR`\n3. 得られた証明を現在の結論に適用する。 演習22.1(2)を適用します。 Lean：`exact TextII.boundedRussellNotMem E A R hR`"
