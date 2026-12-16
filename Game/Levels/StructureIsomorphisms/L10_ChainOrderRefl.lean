import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 10
Title "二元の鎖の反射性"

Introduction "二元の鎖の反射性。定義と既習の定理を一つずつ使いましょう。"

/-- 二元の鎖の反射性。 -/
Statement : TextII.RelRefl TextII.chainOrder := by
  Hint "任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "等号の場合を選びます。"
  Hint (hidden := true) "入力例：`left`。変数名は画面に合わせてください。"
  left
  Hint "反射性です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.chainOrder
NewTheorem TextII.eqOrderPartial

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の元を取ります。 Lean：`intro x`\n2. 選言の左側を示す。 等号の場合を選びます。 Lean：`left`\n3. 両辺が定義上等しいことを確認する。 反射性です。 Lean：`rfl`"
