import Game.Topics.SetFamilies

World "SetFamilies"
Level 15
Title "正の自然数に関するArchimedes性"

Introduction "教科書の自然数は1から始まります。PositiveIndex は第4ワールドの PosNat と同じ部分型です。exists_nat_gt から得た自然数 k を k+1 にして正性を保証します。"

/-- 正の自然数に関するArchimedes性。表示された命題を証明してください。 -/
Statement (x : ℝ) : ∃ n : TextII.PositiveIndex, x < (n.val : ℝ) := by
  Hint "`rcases exists_nat_gt x with ⟨k, hk⟩` で自然数と不等式を取り出します。"
  rcases exists_nat_gt x with ⟨k, hk⟩
  Hint "`have hpos : 0 < k + 1 := Nat.zero_lt_succ k` で正性を得ます。"
  have hpos : 0 < k + 1 := Nat.zero_lt_succ k
  Hint "`refine ⟨⟨k + 1, hpos⟩, ?_⟩` で正の自然数を証人にします。"
  refine ⟨⟨k + 1, hpos⟩, ?_⟩
  Hint "`change x < ((k + 1 : ℕ) : ℝ)` で部分型の値を取り出します。"
  change x < ((k + 1 : ℕ) : ℝ)
  Hint "`rw [Nat.cast_succ]` で自然数の後者の型変換を実数の加法に直します。"
  rw [Nat.cast_succ]
  Hint "`linarith` で x < k から x < k+1 を示します。"
  linarith

NewDefinition TextII.PositiveIndex
NewTheorem Nat.cast_succ

Conclusion "部分型の値とその正性の証明を組み合わせました。講座の push_cast に対応する型変換を明示的な定理で行いました。"
