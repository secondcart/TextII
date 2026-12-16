import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 15
Title "条件分岐：A* の中での値"

Introduction "if ha : P then ... else ... は分岐内で条件の証明を利用できます。真の場合には dif_pos を使います。"

/-- 条件分岐：A* の中での値。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : TextII.sbMap f g a = f a := by
  Hint "古典的な条件判定を利用します。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint "証明に依存する条件分岐を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.sbMap`。変数名は画面に合わせてください。"
  unfold TextII.sbMap
  Hint "ha により真の分岐を選びます。"
  Hint (hidden := true) "入力例：`rw [dif_pos ha]`。変数名は画面に合わせてください。"
  rw [dif_pos ha]

NewTheorem TextII.sbOutsideRange dif_pos
NewDefinition TextII.sbMap

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 古典的な条件判定を利用します。 Lean：`classical`\n2. 定義を展開する。 証明に依存する条件分岐を展開します。 Lean：`unfold TextII.sbMap`\n3. 等式または同値を用いて書き換える。 ha により真の分岐を選びます。 Lean：`rw [dif_pos ha]`"
