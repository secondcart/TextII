import Game.Topics.Quantifiers

World "Quantifiers"
Level 22
Title "演習4.4(2)：自然数の最大元の否定"

Introduction "
教科書の自然数は1,2,…です。Leanの ℕ は0を含むため、TextII.PosNat := {n : ℕ // 0 < n} を使います。n.val は自然数の値です。
"

/-- 演習4.4(2)：自然数の最大元の否定。表示された命題を証明してください。 -/
Statement : (¬ (∃ n : TextII.PosNat, ∀ m : TextII.PosNat, m.val ≤ n.val)) ↔ (∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val) := by
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [TextII.notExists]` で外側の存在量化を否定します。"
  rw [TextII.notExists]
  Hint "指定された規則で式を簡約する。"
  Hint (hidden := true) "`simp only [TextII.notAll, not_le]` で内側の全称量化と不等式を否定します。"
  simp only [TextII.notAll, not_le]

NewDefinition TextII.PosNat
NewTheorem TextII.notExists

Conclusion "
∃ n ∀ m が ∀ n ∃ m に変わりました。範囲と変数の順序は維持しています。
"
