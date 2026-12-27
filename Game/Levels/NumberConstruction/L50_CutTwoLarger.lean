import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 50
Title "2 未満の有理数の集合に最大元はない"

Introduction "
2 は有理数です。それでも 2 未満の有理数のうち、2 に最も近いものを選べないのはなぜでしょうか。
"

/-- 2 未満の有理数の集合に最大元はない。 -/
Statement : ∀ x ∈ TextII.rationalCut 2, ∃ y ∈ TextII.rationalCut 2, x < y := by
  Hint "第48問は境界を自由に選べます。一般の r にどの値を入れると今の主張になりますか。"
  Hint (hidden := true) "入力例　`exact TextII.rationalCutLarger 2`"
  exact TextII.rationalCutLarger 2

NewTheorem TextII.rationalCutIsCut

Conclusion "
### 紙の証明
任意の x < 2 に対して x と 2 の中点は x より大きく 2 未満です。したがって 2 は上限ですが、集合の最大元はありません。
"
