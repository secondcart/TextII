import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 2
Title "元の集合の元は後者にも属する"

Introduction "元の集合の元は後者にも属する。仮定と証明目標を確認しましょう。"

/-- 元の集合の元は後者にも属する。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (hy : E y x) : E y (s x) := by
  Hint "後者の所属条件に帰着します。"
  Hint (hidden := true) "入力例：`apply (hs x y).mpr`。変数名は画面に合わせてください。"
  apply (hs x y).mpr
  Hint "元の集合に属する場合を選びます。"
  Hint (hidden := true) "入力例：`left`。変数名は画面に合わせてください。"
  left
  Hint "仮定を利用します。"
  Hint (hidden := true) "入力例：`exact hy`。変数名は画面に合わせてください。"
  exact hy

NewTheorem TextII.selfMemSucc

Conclusion "元の集合の元は後者にも属するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 後者の所属条件に帰着します。 Lean：`apply (hs x y).mpr`\n2. 選言の左側を示す。 元の集合に属する場合を選びます。 Lean：`left`\n3. 得られた証明を現在の結論に適用する。 仮定を利用します。 Lean：`exact hy`"
