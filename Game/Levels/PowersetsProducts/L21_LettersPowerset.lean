import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 21
Title "三つの元の冪集合を列挙する"

Introduction "
TextII.Letter は a,b,c の三つの異なる元からなる型です。TextII.letters はそれらを集めた有限集合です。空集合、一元集合三つ、二元集合三つ、三元集合一つを列挙します。
"

/-- 三つの元の冪集合を列挙する。 -/
Statement : TextII.letters.powerset = ({∅, {TextII.Letter.a}, {TextII.Letter.b}, {TextII.Letter.c}, {TextII.Letter.a, TextII.Letter.b}, {TextII.Letter.a, TextII.Letter.c}, {TextII.Letter.b, TextII.Letter.c}, {TextII.Letter.a, TextII.Letter.b, TextII.Letter.c}} : Finset (Finset TextII.Letter)) := by
  Hint (strict := true) "Letter の等号は決定可能です。冪集合の列挙が一致するか計算します。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

NewDefinition TextII.Letter TextII.letters

Conclusion "
### 紙の証明
a, b, c のそれぞれを入れるか決めます。元の個数で分ければ、空集合が一つ、一点集合が三つ、二点集合が三つ、全体が一つです。これで過不足なく八つになります。
"
