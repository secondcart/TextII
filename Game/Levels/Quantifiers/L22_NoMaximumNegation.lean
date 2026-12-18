import Game.Doc.CoreObjects
import Game.Topics.Quantifiers

World "Quantifiers"
Level 22
Title "正の自然数に最大元があるという主張の否定"

Introduction "
Lean の自然数 `ℕ` は 0 を含みます。ここでは 1, 2, 3, … を扱うため、値とその値が正である証明を組にした型 `TextII.PosNat` を使います。

`n : TextII.PosNat` から自然数の値を取り出す `n.val` は、画面では `↑n` と表示されます。例えば、画面の `↑m ≤ ↑n` は `m.val ≤ n.val` と入力できます。

「最大元がある」を否定すると、どの候補について何を示せばよいでしょうか。
"

/-- 正の自然数に最大元があるという主張の否定。 -/
Statement : (¬ (∃ n : TextII.PosNat, ∀ m : TextII.PosNat, m.val ≤ n.val)) ↔ (∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val) := by
  Hint "最大の正の自然数が存在しないことを、候補のどれも最大ではないという全称命題に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.notExists]`"
  rw [TextII.notExists]
  Hint "各候補について「どの数も候補以下」を否定します。第16問と同じく、量化記号の内側で全称の否定と不等式の否定を順に書き換えましょう。"
  Hint (hidden := true) "入力例　`simp only [TextII.notAll, not_le]`"
  simp only [TextII.notAll, not_le]

NewDefinition TextII.PosNat Subtype.val
NewTheorem TextII.notExists

Conclusion "
### 紙の証明
最大元があるとは、ある正の自然数 `n` に対し、すべての正の自然数 `m` が `m ≤ n` を満たすことです。これを否定すると、どの `n` に対しても `m ≤ n` を満たさない `m` が存在します。つまり `m > n` です。`m` は `n` に応じて選べます。
"
