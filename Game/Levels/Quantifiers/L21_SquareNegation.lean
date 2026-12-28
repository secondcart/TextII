import Game.Topics.Quantifiers

World "Quantifiers"
Level 21
Title "実数の平方の命題を否定する"

Introduction "
第1問の「すべての実数の平方は 0 以上」を否定すると、どんな実数が存在するという文になるでしょうか。第19問の否定法則で言い換えてから、実際にそのような実数があるかを第1問の結果で判断してみましょう。
"

/-- 実数の平方の命題を否定する。 -/
Statement : (¬ (∀ x : ℝ, 0 ≤ x ^ 2)) ↔ (∃ x : ℝ, x ^ 2 < 0) := by
  Hint "「すべての二乗が非負」の否定を、非負性が破れる実数の存在に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.notAll]`"
  rw [TextII.notAll]
  Hint "第16問と同じく、`∃ x` の内側を `simp only` で書き換えます。0 以上でないことを、狭義の不等式で表しましょう。"
  Hint (hidden := true) "入力例　`simp only [not_le]`"
  simp only [not_le]

NewTheorem TextII.notAll not_le

Conclusion "
### 紙の証明
「すべての x で 0 ≤ x²」の否定は「ある x で 0 ≤ x² が成り立たない」です。実数の順序により後者の条件は x² < 0 と同値です。ここで示したのは二つの文の同値で、実際には両方とも偽です。
"
