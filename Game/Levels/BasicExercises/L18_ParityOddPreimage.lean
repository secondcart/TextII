import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 18
Title "奇数の原像を構成する"

Introduction "終域の正の奇数 y について、原像は ((y+1)/2, false) です。"

/-- 奇数の原像を構成する。 -/
Statement (y : TextII.PosNat) (h : y.val % 2 ≠ 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  Hint "終域の値の正値性を取ります。"
  have hy := y.property
  Hint "奇数の原像の第一成分が正であることを示します。"
  have hp : 0 < (y.val + 1) / 2 := by omega
  Hint "奇数の原像を選びます。"
  refine ⟨(⟨(y.val + 1) / 2, hp⟩, false), ?_⟩
  Hint "部分型の値を比較します。"
  apply Subtype.ext
  Hint "奇数の場合の式を展開します。"
  change 2 * ((y.val + 1) / 2) - 1 = y.val
  Hint "割り算と余りの関係を使います。"
  omega

NewTheorem TextII.parityEvenPreimage

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
