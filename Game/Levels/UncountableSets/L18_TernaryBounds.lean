import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 18
Title "三進級数の値は0以上1以下"

Introduction "三進級数の値は0以上1以下。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 三進級数の値は0以上1以下。 -/
Statement (s : TextII.BitSeq) : 0 ≤ TextII.ternary s ∧ TextII.ternary s ≤ 1 := by
  Hint "上下の評価に分けます。"
  constructor
  Hint "各項が非負なので和も非負です。"
  exact tsum_nonneg (TextII.termNonneg s)
  Hint "各項が重み以下であることと両級数の収束から総和の大小を得ます。"
  have h := Summable.tsum_le_tsum (TextII.termLe s) (TextII.termSummable s) TextII.weightSummable
  Hint "重みの和が1であることを使います。"
  rw [TextII.weightSum] at h
  Hint "左辺は ternary s の定義と一致します。"
  exact h

NewDefinition TextII.ternary
NewTheorem tsum_nonneg Summable.tsum_le_tsum TextII.termSummable TextII.weightSum

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
