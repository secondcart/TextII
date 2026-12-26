import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 16
Title "範囲を A に限った Russell の条件"

Introduction "
第10問で調べた範囲を、すでにある `A` の元だけに限ると、どんな条件が一つ増えますか。

`TextII.BoundedRussellSpec E A R` は `∀ x, E x R ↔ E x A ∧ ¬ E x x` を表します。この条件を満たす対象をここでは `R(A)` と書きます。`R` の存在や一意性は定義からは従いません。
"

/-- 範囲を A に限った Russell の条件。 -/
Statement {U : Type*} (E : U → U → Prop) (A R x : U) (hR : TextII.BoundedRussellSpec E A R) : E x R ↔ E x A ∧ ¬ E x x := by
  Hint "`{hR}` が与える同値を `{x}` に当てはめて、範囲を指定する条件を確かめましょう。"
  Hint (hidden := true) "入力例　`exact {hR} {x}`"
  exact hR x

NewDefinition TextII.BoundedRussellSpec

NewTheorem TextII.boundedRussellMem
DisabledTheorem TextII.boundedRussellMem

Conclusion "
### 証明を振り返る
`x` を残すには、`x` が `A` に属し、自分自身には属さないことが必要です。`x = R` としたときにも、右辺には `E R A` が残ります。
"
