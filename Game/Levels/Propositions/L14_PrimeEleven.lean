import Game.Topics.Propositions

World "Propositions"
Level 14
Title "演習：11は素数である"

Introduction "
ここから三つは確認演習です。「11は素数である」は真偽が定まる文で、命題です。
自然数の素数性は具体的な数について計算で判定できます。前のレベルで学んだ判定タクティクを思い出してください。紙でも11の正の約数を考えましょう。
"

/-- 演習：11は素数である。 -/
Statement : Nat.Prime 11 := by
  Hint (strict := true) "11 は具体的な自然数なので、1 と自分自身以外に正の約数があるかを有限の計算で判定できます。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

Conclusion "
### 紙の証明
11は1より大きく、正の約数は1と11のみなので素数です。`decide` はLeanの素数性の判定手続きから証明を作ります。
紙の課題：`x + 1 = 4` は x の値や量化が指定されていなければ閉じた命題ではありません。例えば実数3を代入すると真、実数2を代入すると偽になります。
"
