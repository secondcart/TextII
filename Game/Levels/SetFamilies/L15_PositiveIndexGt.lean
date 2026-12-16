import Game.Topics.SetFamilies

World "SetFamilies"
Level 15
Title "正の自然数に関するArchimedes性"

Introduction "教科書の自然数は1から始まります。PositiveIndex は第4ワールドの PosNat と同じ部分型です。exists_nat_gt から得た自然数 k を k+1 にして正性を保証します。"

/-- 正の自然数に関するArchimedes性。表示された命題を証明してください。 -/
Statement (x : ℝ) : ∃ n : TextII.PositiveIndex, x < (n.val : ℝ) := by
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases exists_nat_gt x with ⟨k, hk⟩` で自然数と不等式を取り出します。"
  rcases exists_nat_gt x with ⟨k, hk⟩
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hpos : 0 < k + 1 := Nat.zero_lt_succ k` で正性を得ます。"
  have hpos : 0 < k + 1 := Nat.zero_lt_succ k
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine ⟨⟨k + 1, hpos⟩, ?_⟩` で正の自然数を証人にします。"
  refine ⟨⟨k + 1, hpos⟩, ?_⟩
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change x < ((k + 1 : ℕ) : ℝ)` で部分型の値を取り出します。"
  change x < ((k + 1 : ℕ) : ℝ)
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Nat.cast_succ]` で自然数の後者の型変換を実数の加法に直します。"
  rw [Nat.cast_succ]
  Hint "線形の等式・不等式から結論を導く。"
  Hint (hidden := true) "`linarith` で x < k から x < k+1 を示します。"
  linarith

NewDefinition TextII.PositiveIndex
NewTheorem Nat.cast_succ

Conclusion "部分型の値とその正性の証明を組み合わせました。講座の push_cast に対応する型変換を明示的な定理で行いました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases exists_nat_gt x with ⟨k, hk⟩`\n2. 後で利用する中間結果を証明する。 Lean：`have hpos : 0 < k + 1 := Nat.zero_lt_succ k`\n3. 現在のゴールに対応する証明操作を行う。 Lean：`refine ⟨⟨k + 1, hpos⟩, ?_⟩`\n4. 定義上等しい具体的な式に読み替える。 Lean：`change x < ((k + 1 : ℕ) : ℝ)`\n5. 等式または同値を用いて書き換える。 Lean：`rw [Nat.cast_succ]`\n6. 線形の等式・不等式から結論を導く。 Lean：`linarith`"
