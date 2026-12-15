import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 17
Title "偶数の原像を構成する"

Introduction "終域の正の偶数 y について、原像は (y/2, true) です。"

/-- 偶数の原像を構成する。 -/
Statement (y : TextII.PosNat) (h : y.val % 2 = 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  Hint "終域の値の正値性を取ります。"
  have hy := y.property
  Hint "偶数なので半分も正です。"
  have hp : 0 < y.val / 2 := by omega
  Hint "偶数の原像を証人にします。"
  refine ⟨(⟨y.val / 2, hp⟩, true), ?_⟩
  Hint "部分型の値を比較します。"
  apply Subtype.ext
  Hint "偶数の場合の式を展開します。"
  change 2 * (y.val / 2) = y.val
  Hint "割り算と余りの関係を使います。"
  omega

NewTheorem TextII.parityInj

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
