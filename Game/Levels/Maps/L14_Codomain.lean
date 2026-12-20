import Game.Topics.Maps

World "Maps"
Level 14
Title "終域を非負実数に変更する"

Introduction "
第13問を踏まえ、平方写像の終域を `TextII.NonnegReal` に替えます。出力には非負性の証明が付きます。元の写像と型が異なるので、`.val` で実数の部分を取り出して比べましょう。
"

/-- 終域を非負実数に変更する。 -/
Statement (x : ℝ) : (TextII.squareToNonneg x).val = TextII.squareMap x := by
  Hint "`.val` を取ると、値と証明の組のうちどちらが残りますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.squareRange
NewDefinition TextII.NonnegReal TextII.squareToNonneg

Conclusion "
### 証明を振り返る
終域を非負実数にすると、出力には値と非負性の証明が組になります。数値の部分を取り出すと元の平方写像と同じです。
"
