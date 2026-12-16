import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 37
Title "濃度の比較：反射性"

Introduction "恒等写像の単射性を利用します。"

/-- 濃度の比較：反射性。 -/
Statement (α : Type*) : TextII.SizeLE α α := by
  Hint "恒等写像を選びます。"
  Hint (hidden := true) "入力例：`apply TextII.sizeLEOfInj (id : α → α)`。変数名は画面に合わせてください。"
  apply TextII.sizeLEOfInj (id : α → α)
  Hint "恒等写像の値の等号を仮定します。"
  Hint (hidden := true) "入力例：`intro a b h`。変数名は画面に合わせてください。"
  intro a b h
  Hint "値の等号は入力の等号そのものです。"
  Hint (hidden := true) "入力例：`exact h`。変数名は画面に合わせてください。"
  exact h

NewTheorem TextII.intervalSameSize

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 恒等写像を選びます。 Lean：`apply TextII.sizeLEOfInj (id : α → α)`\n2. 仮定を置くか、任意の対象を固定する。 恒等写像の値の等号を仮定します。 Lean：`intro a b h`\n3. 得られた証明を現在の結論に適用する。 値の等号は入力の等号そのものです。 Lean：`exact h`"
