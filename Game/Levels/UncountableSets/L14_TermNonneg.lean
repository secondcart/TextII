import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 14
Title "三進級数の各項は非負"

Introduction "三進級数の各項は非負。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 三進級数の各項は非負。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : 0 ≤ TextII.bitTerm s n := by
  Hint "重みも桁も非負なので、積も非負です。"
  exact mul_nonneg (TextII.weightNonneg n) (TextII.digitBounds (s n)).1

NewDefinition TextII.bitTerm
NewTheorem TextII.digitBounds TextII.weightNonneg

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
