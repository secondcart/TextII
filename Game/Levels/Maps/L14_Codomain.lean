import Game.Topics.Maps

World "Maps"
Level 14
Title "終域を非負実数に変更する"

Introduction "squareToNonneg の終域 NonnegReal は非負性の証明を持つ部分型です。squareMap の終域は ℝ です。型が異なるので二つの写像をそのまま等号で比較できません。"

/-- 終域を非負実数に変更する。表示された命題を証明してください。 -/
Statement (x : ℝ) : (TextII.squareToNonneg x).val = TextII.squareMap x := by
  Hint "部分型の値を取り出すと同じ平方です。"
  rfl

NewTheorem TextII.squareRange
NewDefinition TextII.NonnegReal TextII.squareToNonneg

Conclusion "値の対応が同じでも、終域が異なれば別の写像です。"
