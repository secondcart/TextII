import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 13
Title "順序対は順番を区別する"

Introduction "(1, 2) と (2, 1) が等しいと仮定すると、第一成分が等しくなり矛盾します。"

/-- 順序対は順番を区別する。表示された命題を証明してください。 -/
Statement : ((1, 2) : ℕ × ℕ) ≠ (2, 1) := by
  Hint "二つの順序対が等しいと仮定します。"
  intro h
  Hint "第一成分を取り出す関数を等号に適用し、1 = 2 を得ます。"
  have hbad : (1 : ℕ) = 2 := congrArg (fun p : ℕ × ℕ => p.1) h
  Hint "自然数 1 と 2 の等号は成立しないため矛盾します。"
  norm_num at hbad

NewTheorem TextII.pairEqIff

Conclusion "一般の順序対は、成分を入れ替えると異なる対象になります。"
