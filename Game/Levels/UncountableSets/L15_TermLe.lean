import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 15
Title "三進級数の各項は重み以下"

Introduction "三進級数の各項は重み以下。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 三進級数の各項は重み以下。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s n ≤ TextII.weight n := by
  Hint "桁が1以下である不等式の両辺に、非負な重みを掛けます。"
  have h := mul_le_mul_of_nonneg_left (TextII.digitBounds (s n)).2 (TextII.weightNonneg n)
  Hint "右辺の1との積を整理します。"
  rw [mul_one] at h
  Hint "左辺は三進級数の項の定義と一致します。"
  exact h

NewTheorem mul_le_mul_of_nonneg_left mul_one

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
