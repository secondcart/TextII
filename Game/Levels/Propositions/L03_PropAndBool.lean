import Game.Doc.CoreObjects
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

/-- PropとBoolを区別する。 -/
Statement : decide ((2 : ℕ) + 3 = 5) = true ∧
    decide ((2 : ℕ) + 3 = 6) = false := by
  Hint "等式の真偽を判定した結果が、指定された二つの真偽値と合うか別々に確かめます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "2 + 3 は 5 です。最初の判定結果は真になります。"
  Hint (hidden := true) "入力例　`decide`"
  decide
  Hint "同じ和を今度は 6 と比べます。等しくないので判定結果は偽です。"
  Hint (hidden := true) "入力例　`decide`"
  decide

NewDefinition Bool Bool.true Bool.false
NewTactic constructor decide

Conclusion "
### 証明を振り返る
`2 + 3 = 5` は真なので判定結果は `true`、`2 + 3 = 6` は偽なので判定結果は `false` です。今回証明したのは、この二つの判定結果がそれぞれ予想どおりになるという主張です。

### 紙で考える課題
`True`、`false`、`2 + 3 = 5`、`decide ((2 : ℕ) + 3 = 5)` の型は、それぞれ `Prop` と `Bool` のどちらでしょうか。最後の二つの式は何が違うでしょうか。
"
