import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 37
Title "濃度の比較：反射性"

Introduction "
第36問では、別々の型を二方向の単射で比べました。ここからは `TextII.SizeLE` の性質を調べます。任意の型を自分自身と比べるには、どんな写像が使えますか。
"

/-- 濃度の比較：反射性。 -/
Statement (α : Type*) : TextII.SizeLE α α := by
  Hint "恒等写像を選びます。"
  Hint (hidden := true) "入力例　`apply TextII.sizeLEOfInj (id : {α} → {α})`"
  apply TextII.sizeLEOfInj (id : α → α)
  Hint "恒等写像の値の等号を仮定します。"
  Hint (hidden := true) "入力例　`intro a b h`"
  intro a b h
  Hint "値の等号は入力の等号そのものです。"
  Hint (hidden := true) "入力例　`exact {h}`"
  exact h

NewTheorem TextII.intervalSameSize

Conclusion "
### 証明を振り返る
恒等写像の出力が等しいとき、それはそのまま入力の等式です。したがってどの型にも自分自身への単射があり、濃度の比較は反射的です。
"
