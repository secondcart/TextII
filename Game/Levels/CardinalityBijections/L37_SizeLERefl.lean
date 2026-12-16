import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 37
Title "濃度の比較：反射性"

Introduction "
濃度の大小を単射が存在する向きで読みます。両方向の単射を一つの全単射にまとめるときに先ほどの定理を使えます。

恒等写像の単射性を利用します。
"

/-- 濃度の比較：反射性。 -/
Statement (α : Type*) : TextII.SizeLE α α := by
  Hint (strict := true) "恒等写像を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.sizeLEOfInj (id : {α} → {α})`"
  apply TextII.sizeLEOfInj (id : α → α)
  Hint (strict := true) "恒等写像の値の等号を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b h`"
  intro a b h
  Hint (strict := true) "値の等号は入力の等号そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}`"
  exact h

NewTheorem TextII.intervalSameSize

Conclusion "
### 証明を振り返る
恒等写像はいつでも単射です。自分と同じ型へのこの埋め込みが、濃度の比較における反射性を与えます。
"
