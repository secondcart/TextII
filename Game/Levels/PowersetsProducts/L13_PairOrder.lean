import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 13
Title "順序対は順番を区別する"

Introduction "
成分を入れ替えると順序対は一般に別物になります。第12問のように等号の両辺から第一成分を取り出し、仮にこの二組が等しいとしたら何が従うか考えましょう。
"

/-- 順序対は順番を区別する。 -/
Statement : ((1, 2) : ℕ × ℕ) ≠ (2, 1) := by
  Hint "二つの順序対が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "第一成分を取り出す関数を等号に適用し、1 = 2 を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : (1 : ℕ) = 2 := congrArg Prod.fst {h}`"
  have hbad : (1 : ℕ) = 2 := congrArg Prod.fst h
  Hint "自然数 1 と 2 の等号は成立しないため矛盾します。"
  Hint (hidden := true) "入力例　`norm_num at {hbad}`"
  norm_num at hbad

NewTheorem TextII.pairEqIff

Conclusion "
### 証明を振り返る
(1, 2) と (2, 1) が等しければ第一成分も等しく、1 = 2 となります。順序対では成分の位置が情報の一部です。
"
