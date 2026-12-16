import Game.Topics.Propositions

World "Propositions"
Level 7
Title "実数xを固定した命題"

Introduction "
仮定欄に `x : ℝ` が宣言されています。数学で「実数 x を任意に一つ取る」と述べた状況です。
x の値は具体的に分かりませんが、`SquareNonnegative x` はその文脈で `Prop` の式です。x は証明では任意の実数として扱います。定義を開いた後、平方の非負性 `sq_nonneg x` を使えます。
"

/-- 実数xを固定した命題。 -/
Statement (x : ℝ) : SquareNonnegative x := by
  Hint (strict := true) "x の符号は分かりません。述語の定義に戻り、二乗について何を示すか確かめましょう。"
  Hint (hidden := true) (strict := true) "入力例　`unfold SquareNonnegative`"
  unfold SquareNonnegative
  Hint (strict := true) "実数の二乗は必ず非負です。任意の実数に使えるこの事実を x に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact sq_nonneg {x}`"
  exact sq_nonneg x

NewTheorem sq_nonneg

Conclusion "
### 紙の証明
実数 x を固定すれば平方 x² は0以上です。`sq_nonneg x` はこの事実の証明です。
ここで x はすでに文脈にあるので `intro x` は不要です。証明全体は任意の実数について成り立つ形に一般化されています。
"
