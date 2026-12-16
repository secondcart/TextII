import Game.Topics.OrderRelations

World "OrderRelations"
Level 33
Title "演習12.4-A：冪集合の最大元"

Introduction "教科書の二元集合の例を一般の集合 X に拡張します。"

/-- 演習12.4-A：冪集合の最大元。表示された命題を証明してください。 -/
Statement {α : Type*} (X : Set α) : TextII.GreatestIn (fun S T : Set α => S ⊆ T) (Set.powerset X) X := by
  Hint "所属と最大性を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "X が自分の部分集合であることを示します。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "反射性です。"
  Hint (hidden := true) "入力例：`exact hx`。変数名は画面に合わせてください。"
  exact hx
  Hint "冪集合の任意の元 S を取ります。"
  Hint (hidden := true) "入力例：`intro S hS`。変数名は画面に合わせてください。"
  intro S hS
  Hint "冪集合への所属が X への包含です。"
  Hint (hidden := true) "入力例：`exact hS`。変数名は画面に合わせてください。"
  exact hS

NewTheorem TextII.openInf

Conclusion "冪集合の最大元は X です。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 所属と最大性を分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 X が自分の部分集合であることを示します。 Lean：`intro x hx`\n3. 得られた証明を現在の結論に適用する。 反射性です。 Lean：`exact hx`\n4. 仮定を置くか、任意の対象を固定する。 冪集合の任意の元 S を取ります。 Lean：`intro S hS`\n5. 得られた証明を現在の結論に適用する。 冪集合への所属が X への包含です。 Lean：`exact hS`"
