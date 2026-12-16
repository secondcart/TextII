import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 25
Title "具体例：包含と非所属を同時に証明する"

Introduction "具体例：包含と非所属を同時に証明する。仮定と目標の意味を一つずつ確かめましょう。"

/-- 具体例：包含と非所属を同時に証明する。 -/
Statement : TextII.ObjectSubset TextII.toyMem true true ∧ ¬ TextII.toyMem true true := by
  Hint "一般定理に具体的な関係と対象を代入します。"
  Hint (hidden := true) "入力例：`exact TextII.boundedRussellBoth TextII.toyMem true true TextII.toyBounded`。変数名は画面に合わせてください。"
  exact TextII.boundedRussellBoth TextII.toyMem true true TextII.toyBounded

NewTheorem TextII.boundedRussellBoth TextII.toyBounded

Conclusion "具体例：包含と非所属を同時に証明するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 一般定理に具体的な関係と対象を代入します。 Lean：`exact TextII.boundedRussellBoth TextII.toyMem true true TextII.toyBounded`"
