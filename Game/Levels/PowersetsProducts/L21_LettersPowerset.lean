import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 21
Title "演習9.6：三つの元の冪集合を列挙する"

Introduction "TextII.Letter は a,b,c の三つの異なる元からなる型です。TextII.letters はそれらを集めた有限集合です。空集合、一元集合三つ、二元集合三つ、三元集合一つを列挙します。"

/-- 演習9.6：三つの元の冪集合を列挙する。表示された命題を証明してください。 -/
Statement : TextII.letters.powerset = ({∅, {TextII.Letter.a}, {TextII.Letter.b}, {TextII.Letter.c}, {TextII.Letter.a, TextII.Letter.b}, {TextII.Letter.a, TextII.Letter.c}, {TextII.Letter.b, TextII.Letter.c}, {TextII.Letter.a, TextII.Letter.b, TextII.Letter.c}} : Finset (Finset TextII.Letter)) := by
  Hint "Letter の等号は決定可能です。 で冪集合の列挙が一致するか計算します。"
  Hint (hidden := true) "Letter の等号は決定可能です。`decide` で冪集合の列挙が一致するか計算します。"
  decide

NewDefinition TextII.Letter TextII.letters

Conclusion "異なる三つの元からは 8 個の部分集合が作られます。\n\n### 証明の流れとLeanの対応\n1. 決定可能な命題を計算で確認する。 Lean：`decide`"
