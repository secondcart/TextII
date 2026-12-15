import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 36
Title "実数内の有理数全体は可算"

Introduction "実数内の有理数全体は可算。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 実数内の有理数全体は可算。 -/
Statement : TextII.rationalReals.Countable := by
  Hint "第19ワールドの有理数の可算性を型クラスとして導入します。"
  letI : Countable ℚ := TextII.rationalsCountable
  Hint "可算型からの写像の像は可算です。"
  exact TextII.countableRange (fun q : ℚ => (q : ℝ))

NewDefinition TextII.rationalReals

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
