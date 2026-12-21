import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 20
Title "構成した写像は単射"

Introduction "
第17〜19問で三つの場合を扱いました。二つの入力についてそれぞれ内外を分けると四通りです。第19問を向きを変えて使うのはどの場合でしょうか。
"

/-- 構成した写像は単射。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) : Function.Injective (TextII.sbMap f g) := by
  Hint "二つの入力と出力の等号を取ります。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "{a} の所属で場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases ha : {a} ∈ TextII.sbStar {f} {g}`"
  by_cases ha : a ∈ TextII.sbStar f g
  Hint (strict := true) "{a} が内側の場合、{b} の所属で分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hb : {b} ∈ TextII.sbStar {f} {g}`"
  by_cases hb : b ∈ TextII.sbStar f g
  Hint "両方とも内側の定理を適用します。"
  Hint (hidden := true) "入力例　`exact TextII.sbBothInside {f} {g} {hf} {a} {b} {ha} {hb} {hab}`"
  exact TextII.sbBothInside f g hf a b ha hb hab
  Hint "{a} が内側、{b} が外側なら矛盾します。"
  Hint (hidden := true) "入力例　`exact False.elim (TextII.sbMixed {f} {g} {a} {b} {ha} {hb} {hab})`"
  exact False.elim (TextII.sbMixed f g a b ha hb hab)
  Hint (strict := true) "{a} が外側の場合、{b} の所属で分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hb : {b} ∈ TextII.sbStar {f} {g}`"
  by_cases hb : b ∈ TextII.sbStar f g
  Hint "{b} が内側なので順番を逆にして矛盾を導きます。"
  Hint (hidden := true) "入力例　`exact False.elim (TextII.sbMixed {f} {g} {b} {a} {hb} {ha} {hab}.symm)`"
  exact False.elim (TextII.sbMixed f g b a hb ha hab.symm)
  Hint "両方が外側の場合の定理を適用します。"
  Hint (hidden := true) "入力例　`exact TextII.sbBothOutside {f} {g} {a} {b} {ha} {hb} {hab}`"
  exact TextII.sbBothOutside f g a b ha hb hab

NewTheorem TextII.sbMixed

Conclusion "
### 紙の証明
排中律を使い、`by_cases` で a と b がそれぞれ `A*` に入るかどうかを分けます。両方が内側なら f の単射性、両方が外側なら g による復元で `a = b` です。一方だけが内側なら、第19問により出力の一致が矛盾します。
"
