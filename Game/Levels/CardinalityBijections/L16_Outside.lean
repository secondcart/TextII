import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 16
Title "条件分岐：A* の外での値"

Introduction "偽の場合は g の原像を選びます。Classical.choose_spec により原像が条件を満たすことを得ます。"

/-- 条件分岐：A* の外での値。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : g (TextII.sbMap f g a) = a := by
  Hint "古典的な条件判定を利用します。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint "条件分岐を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.sbMap`。変数名は画面に合わせてください。"
  unfold TextII.sbMap
  Hint "偽の分岐を選びます。"
  Hint (hidden := true) "入力例：`rw [dif_neg ha]`。変数名は画面に合わせてください。"
  rw [dif_neg ha]
  Hint "選んだ原像の性質を取り出します。"
  Hint (hidden := true) "入力例：`exact Classical.choose_spec (TextII.sbOutsideRange f g a ha)`。変数名は画面に合わせてください。"
  exact Classical.choose_spec (TextII.sbOutsideRange f g a ha)

NewTheorem dif_neg TextII.sbInside

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 古典的な条件判定を利用します。 Lean：`classical`\n2. 定義を展開する。 条件分岐を展開します。 Lean：`unfold TextII.sbMap`\n3. 等式または同値を用いて書き換える。 偽の分岐を選びます。 Lean：`rw [dif_neg ha]`\n4. 得られた証明を現在の結論に適用する。 選んだ原像の性質を取り出します。 Lean：`exact Classical.choose_spec (TextII.sbOutsideRange f g a ha)`"
