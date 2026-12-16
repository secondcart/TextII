import Game.Topics.Propositions

World "Propositions"
Level 7
Title "実数xを固定した命題"

Introduction "
仮定欄に `x : ℝ` が宣言されています。数学で「実数 x を任意に一つ取る」と述べた状況です。
x の値は具体的に分かりませんが、`SquareNonnegative x` はその文脈で `Prop` の式です。x は証明では任意の実数として扱います。定義を開いた後、平方の非負性 `sq_nonneg x` を使えます。
"

/-- 実数xを固定した命題。表示された命題を証明してください。 -/
Statement (x : ℝ) : SquareNonnegative x := by
  Hint "定義を展開する。"
  Hint (hidden := true) "`unfold SquareNonnegative` で非負性を表す不等式にします。"
  unfold SquareNonnegative
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact sq_nonneg {x}` で任意の実数の平方が非負であるという既知の定理を使います。"
  exact sq_nonneg x

NewTheorem sq_nonneg

Conclusion "
実数 x を固定すれば平方 x² は0以上です。`sq_nonneg x` はこの事実の証明です。
ここで x はすでに文脈にあるので `intro x` は不要です。証明全体は任意の実数について成り立つ形に一般化されています。
"
