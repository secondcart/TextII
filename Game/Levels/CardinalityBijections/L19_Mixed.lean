import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 19
Title "単射性の核心：中側と外側の衝突はない"

Introduction "
星印の集合の内側では f、外側では g の逆向きの対応を使います。入力が別々の側にあるときに衝突が起こらない理由が鍵です。

A* が合成写像について閉じているからこそ、異なる分岐の出力が一致することはありません。
"

/-- 単射性の核心：中側と外側の衝突はない。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) : TextII.sbMap f g a ≠ TextII.sbMap f g b := by
  Hint (strict := true) "出力が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro heq`"
  intro heq
  Hint (strict := true) "中側の出力を {f} {a} に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.sbInside {f} {g} {a} {ha}] at {heq}`"
  rw [TextII.sbInside f g a ha] at heq
  Hint (strict := true) "両辺に {g} を適用して外側の計算規則をつなげます。"
  Hint (hidden := true) (strict := true) "入力例　`have hab : {g} ({f} {a}) = {b} := (congrArg {g} {heq}).trans (TextII.sbOutside {f} {g} {b} {hb})`"
  have hab : g (f a) = b := (congrArg g heq).trans (TextII.sbOutside f g b hb)
  Hint (strict := true) "閉性により {g} ({f} {a}) は A* に属します。"
  Hint (hidden := true) (strict := true) "入力例　`have hm := TextII.sbStarClosed {f} {g} {a} {ha}`"
  have hm := TextII.sbStarClosed f g a ha
  Hint (strict := true) "{g} ({f} {a}) を {b} に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hab}] at {hm}`"
  rw [hab] at hm
  Hint (strict := true) "{b} が外側である仮定と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hb} {hm}`"
  exact hb hm

NewTheorem TextII.sbBothOutside

Conclusion "
### 証明を振り返る
内側の a と外側の b が同じ値に写ると、両辺に g を作用させて b = g (f a) です。A* の閉性から b も内側となり、矛盾します。
"
