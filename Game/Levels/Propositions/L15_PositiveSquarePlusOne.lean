import Game.Topics.Propositions

World "Propositions"
Level 15
Title "演習：すべての実数で平方＋1は正"

Introduction "
すべての実数について、平方に1を加えた数が正であることを証明します。平方が非負であることを利用しましょう。
`nlinarith` は多項式の等式や不等式を扱える自動証明タクティクです。`nlinarith [sq_nonneg x]` の角括弧は追加で用いる証明を指定しています。
"

/-- 演習：すべての実数で平方＋1は正。 -/
Statement : ∀ x : ℝ, x ^ 2 + 1 > 0 := by
  Hint (strict := true) "値を代入して試すだけでは全称命題を示せません。任意の実数を一つ固定しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "二乗が 0 以上であることを使います。両辺に 1 を足したとき、左辺は少なくともいくつですか？"
  Hint (hidden := true) (strict := true) "入力例　`nlinarith [sq_nonneg {x}]`"
  nlinarith [sq_nonneg x]

NewTactic nlinarith

Conclusion "
### 紙の証明
任意の実数 x について x² ≥ 0 なので x² + 1 ≥ 1 > 0 です。
紙の課題：`∀ x : ℝ, x ^ 2 > y` では y が自由に残ります。例えば y = -1 なら真、y = 0 なら x = 0 が反例です。y の指定なしでは閉じた命題ではありません。
"
