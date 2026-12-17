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
  Hint "値を代入して試すだけでは全称命題を示せません。任意の実数を一つ固定しましょう。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "二乗が 0 以上であることを使います。両辺に 1 を足したとき、左辺は少なくともいくつですか？"
  Hint (hidden := true) "入力例　`nlinarith [sq_nonneg {x}]`"
  nlinarith [sq_nonneg x]

NewTactic nlinarith

Conclusion "
### 紙の証明
任意の実数 x について x² ≥ 0 なので x² + 1 ≥ 1 > 0 です。

### 紙で考える課題
実数についての式 `∀ x : ℝ, x ^ 2 > y` で、束縛変数と自由変数はそれぞれどれでしょうか。`y` にどんな実数を入れると主張が真になりますか。偽になる場合は反例も挙げましょう。
"
