import Game.Topics.Quantifiers

World "Quantifiers"
Level 22
Title "自然数の最大元の否定"

Introduction "
自然数は1,2,…です。Leanの ℕ は0を含むため、TextII.PosNat := {n : ℕ // 0 < n} を使います。n.val は自然数の値です。
"

/-- 自然数の最大元の否定。 -/
Statement : (¬ (∃ n : TextII.PosNat, ∀ m : TextII.PosNat, m.val ≤ n.val)) ↔ (∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val) := by
  Hint (strict := true) "最大の正の自然数が存在しないことを、候補のどれも最大ではないという全称命題に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.notExists]`"
  rw [TextII.notExists]
  Hint (strict := true) "各候補について「どの数も候補以下」を否定します。候補以下でない数が一つ必要です。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.notAll, not_le]`"
  simp only [TextII.notAll, not_le]

NewDefinition TextII.PosNat
NewTheorem TextII.notExists

Conclusion "
### 紙の証明
最大元があるとは「ある n がどの m 以上でもある」ということです。否定を順に内側へ移すと「どの n に対しても n を超える m がある」となります。m は n に応じて選べます。
"
