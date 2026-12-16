import Game.Topics.Maps

World "Maps"
Level 14
Title "終域を非負実数に変更する"

Introduction "
squareToNonneg の終域 NonnegReal は非負性の証明を持つ部分型です。squareMap の終域は ℝ です。型が異なるので二つの写像をそのまま等号で比較できません。
"

/-- 終域を非負実数に変更する。 -/
Statement (x : ℝ) : (TextII.squareToNonneg x).val = TextII.squareMap x := by
  Hint (strict := true) "部分型の値を取り出すと同じ平方です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.squareRange
NewDefinition TextII.NonnegReal TextII.squareToNonneg

Conclusion "
### 証明を振り返る
終域を非負実数にすると、出力には値と非負性の証明が組になります。数値の部分を取り出すと元の平方写像と同じです。
"
