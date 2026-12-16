import Game.Topics.Quantifiers

World "Quantifiers"
Level 21
Title "演習4.4(1)：実数の平方の命題を否定する"

Introduction "
否定文を作る演習です。平方が負になる実数を実際に探す問題ではありません。
"

/-- 演習4.4(1)：実数の平方の命題を否定する。表示された命題を証明してください。 -/
Statement : (¬ (∀ x : ℝ, 0 ≤ x ^ 2)) ↔ (∃ x : ℝ, x ^ 2 < 0) := by
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [TextII.notAll]` で全称量化を否定します。"
  rw [TextII.notAll]
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "`simp only [not_le]` で ¬(0≤x²) を x²<0 に変えます。"
  simp only [not_le]

NewTheorem TextII.notAll not_le

Conclusion "
得られた否定文は偽です。第1問の真偽の証明とは役割が異なります。
"
