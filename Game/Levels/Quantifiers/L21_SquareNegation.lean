import Game.Topics.Quantifiers

World "Quantifiers"
Level 21
Title "実数の平方の命題を否定する"

Introduction "
否定文を作る演習です。平方が負になる実数を実際に探す問題ではありません。

式を整理して `(∃ x, ¬0 ≤ x ^ 2) ↔ ∃ x, x ^ 2 < 0` という形で考えてみましょう。
"

/-- 実数の平方の命題を否定する。 -/
Statement : (¬ (∀ x : ℝ, 0 ≤ x ^ 2)) ↔ (∃ x : ℝ, x ^ 2 < 0) := by
  Hint (strict := true) "「すべての二乗が非負」の否定を、非負性が破れる実数の存在に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.notAll]`"
  rw [TextII.notAll]
  Hint (strict := true) "0 以上でないことは 0 より小さいことです。存在記号の内側を直します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [not_le]`"
  simp only [not_le]

NewTheorem TextII.notAll not_le

Conclusion "
### 紙の証明
「すべての x で 0 ≤ x²」の否定は「ある x で 0 ≤ x² が成り立たない」です。実数の順序により後者の条件は x² < 0 と同値です。ここで示したのは二つの文の同値で、実際には両方とも偽です。
"
