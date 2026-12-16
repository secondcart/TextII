import Game.Topics.CardinalityBijections

open Set
open scoped Classical

World "CardinalityBijections"
Level 25
Title "構成した写像は全射"

Introduction "
出力 b を固定して g b の場所で場合分けします。星印の集合に入るなら、出発点にはなれないので一段階戻れます。

g(b) が A* に属するかどうかで、二種類の証人を使い分けます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 構成した写像は全射。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) : Function.Surjective (TextII.sbMap f g) := by
  Hint (strict := true) "終域の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro b`"
  intro b
  Hint (strict := true) "{g} {b} の所属で分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hb : {g} {b} ∈ TextII.sbStar {f} {g}`"
  by_cases hb : g b ∈ TextII.sbStar f g
  Hint (strict := true) "中側の証人の存在を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sbSurjInside {f} {g} {hg} {b} {hb}`"
  exact TextII.sbSurjInside f g hg b hb
  Hint (strict := true) "外側の証人の存在を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sbSurjOutside {f} {g} {hg} {b} {hb}`"
  exact TextII.sbSurjOutside f g hg b hb

NewTheorem TextII.sbSurjOutside

Conclusion "
### 紙の証明
b を任意に取る。g(b) が星印の集合の外なら、その点自身から b に戻れる。内なら g(b) は第 0 段階には入らないので、ある内側の点 a から一往復して得られる。g の単射性から f(a) = b である。
"
