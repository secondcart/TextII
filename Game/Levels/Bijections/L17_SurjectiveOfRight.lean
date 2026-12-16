import Game.Topics.Bijections

World "Bijections"
Level 17
Title "右逆写像があれば全射"

Introduction "右逆写像の条件は任意の y について f (g y) = y です。"

/-- 右逆写像があれば全射。 -/
Statement {α β : Type*} {f : α → β} {g : β → α} (hr : Function.RightInverse g f) : Function.Surjective f := by
  Hint "終域の任意の元 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "右逆写像による値 g y を入力の証人に選びます。"
  Hint (hidden := true) "入力例：`refine ⟨g y, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨g y, ?_⟩
  Hint "右逆写像の条件 f (g y) = y を使います。"
  Hint (hidden := true) "入力例：`exact hr y`。変数名は画面に合わせてください。"
  exact hr y

NewDefinition Function.RightInverse

Conclusion "右逆写像が存在すれば全射性が従います。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 終域の任意の元 y を取ります。 Lean：`intro y`\n2. 現在のゴールに対応する証明操作を行う。 右逆写像による値 g y を入力の証人に選びます。 Lean：`refine ⟨g y, ?_⟩`\n3. 得られた証明を現在の結論に適用する。 右逆写像の条件 f (g y) = y を使います。 Lean：`exact hr y`"
