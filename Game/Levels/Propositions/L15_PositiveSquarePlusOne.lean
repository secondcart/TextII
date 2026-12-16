import Game.Topics.Propositions

World "Propositions"
Level 15
Title "演習：すべての実数で平方＋1は正"

Introduction "
すべての実数について、平方に1を加えた数が正であることを証明します。平方が非負であることを利用しましょう。
`nlinarith` は多項式の等式や不等式を扱える自動証明タクティクです。`nlinarith [sq_nonneg x]` の角括弧は追加で用いる証明を指定しています。
"

/-- 演習：すべての実数で平方＋1は正。表示された命題を証明してください。 -/
Statement : ∀ x : ℝ, x ^ 2 + 1 > 0 := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x` で任意の実数を取ります。"
  intro x
  Hint "多項式の等式・不等式から結論を導く。"
  Hint (hidden := true) "`nlinarith [sq_nonneg {x}]` で平方の非負性を使い、不等式を示します。"
  nlinarith [sq_nonneg x]

NewTactic nlinarith

Conclusion "
任意の実数 x について x² ≥ 0 なので x² + 1 ≥ 1 > 0 です。
紙の課題：`∀ x : ℝ, x ^ 2 > y` では y が自由に残ります。例えば y = -1 なら真、y = 0 なら x = 0 が反例です。y の指定なしでは閉じた命題ではありません。
"
