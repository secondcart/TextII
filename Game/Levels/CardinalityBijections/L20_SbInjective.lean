import Game.Topics.CardinalityBijections

open Set
open scoped Classical

World "CardinalityBijections"
Level 20
Title "構成した写像は単射"

Introduction "
二つの入力が A* に属するかで四通りに分けます。既に証明した三つの補助定理を組み合わせます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 構成した写像は単射。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) : Function.Injective (TextII.sbMap f g) := by
  Hint (strict := true) "二つの入力と出力の等号を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "{a} の所属で場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases ha : {a} ∈ TextII.sbStar {f} {g}`"
  by_cases ha : a ∈ TextII.sbStar f g
  Hint (strict := true) "{a} が中側の場合、{b} の所属で分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hb : {b} ∈ TextII.sbStar {f} {g}`"
  by_cases hb : b ∈ TextII.sbStar f g
  Hint (strict := true) "両方とも中側の定理を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sbBothInside {f} {g} {hf} {a} {b} {ha} {hb} {hab}`"
  exact TextII.sbBothInside f g hf a b ha hb hab
  Hint (strict := true) "{a} が中側、{b} が外側なら矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim (TextII.sbMixed {f} {g} {a} {b} {ha} {hb} {hab})`"
  exact False.elim (TextII.sbMixed f g a b ha hb hab)
  Hint (strict := true) "{a} が外側の場合、{b} の所属で分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hb : {b} ∈ TextII.sbStar {f} {g}`"
  by_cases hb : b ∈ TextII.sbStar f g
  Hint (strict := true) "{b} が中側なので順番を逆にして矛盾を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim (TextII.sbMixed {f} {g} {b} {a} {hb} {ha} {hab}.symm)`"
  exact False.elim (TextII.sbMixed f g b a hb ha hab.symm)
  Hint (strict := true) "両方が外側の場合の定理を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sbBothOutside {f} {g} {a} {b} {ha} {hb} {hab}`"
  exact TextII.sbBothOutside f g a b ha hb hab

NewTheorem TextII.sbMixed

Conclusion "
### 紙の証明
二点がともに星印の集合内なら f の単射性を使う。ともに外なら出力を g で戻すと入力が一致する。内と外の出力が一致すると、内の点を一往復した点が外にあることになり、集合の閉性に反する。
"
