import Game.Topics.Propositions

World "Propositions"
Level 3
Title "PropとBoolを区別する"

Introduction "
### 命題と計算結果
`2 + 3 = 5` は `Prop` の命題です。`true` と `false` は `Bool` 型のデータです。大文字の `True`、`False` とは異なります。
判定可能な命題 P に対し、式 `decide P : Bool` は真偽の判定結果を返します。すべての命題に実行可能な判定方法があるわけではありません。
ここでは二つの判定結果を等式として確認します。ゴール全体は `∧` で結ばれた命題です。タクティクの `decide` は、判定可能なゴールが真と計算できる場合に証明を作ります。式の `decide P` と役割を区別してください。
"

/-- PropとBoolを区別する。表示された命題を証明してください。 -/
Statement : decide ((2 : ℕ) + 3 = 5) = true ∧
    decide ((2 : ℕ) + 3 = 6) = false := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二つの等式に分けましょう。"
  constructor
  Hint "1つ目は真な等式の判定です。タクティク  で確認できます。"
  Hint (hidden := true) "1つ目は真な等式の判定です。タクティク `decide` で確認できます。"
  decide
  Hint "次は偽な等式の判定結果が  であることです。 を実行しましょう。"
  Hint (hidden := true) "次は偽な等式の判定結果が `false` であることです。`decide` を実行しましょう。"
  decide

NewTactic constructor decide

Conclusion "
`2 + 3 = 5` は真、`2 + 3 = 6` は偽です。それぞれの判定結果は `true` と `false` になります。
紙で考える課題：`True`、`false`、`2 + 3 = 5`、`decide ((2 : ℕ) + 3 = 5)` の型を区別してください。順に `Prop`、`Bool`、`Prop`、`Bool` です。最後の式は証明そのものではありません。
"
