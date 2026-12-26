import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 18
Title "R(A) は自分自身に属するか"

Introduction "
第17問で使わなかった連言の後半に注目しましょう。`R` 自身が `R` に入るとしたら、後半は何を意味しますか。
"

/-- R(A) は自分自身に属するか。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R R := by
  Hint "自己所属の否定を示すために、`{R}` が自分自身に属すると仮定しましょう。"
  Hint (hidden := true) "入力例　`intro hRR`"
  intro hRR
  Hint (strict := true) "`{hR}` の対象を `{R}` とし、順方向に `{hRR}` を渡して連言を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {E} {R} {A} ∧ ¬ {E} {R} {R} := ({hR} {R}).mp {hRR}`"
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  Hint "`{h}` の第二成分は、出発点の `{hRR}` を否定しています。"
  Hint (hidden := true) "入力例　`exact {h}.2 {hRR}`"
  exact h.2 hRR

NewTheorem TextII.boundedRussellNoSelf
DisabledTheorem TextII.boundedRussellNoSelf

Conclusion "
### 証明を振り返る
`R ∈ R` から `R ∈ A ∧ R ∉ R` が従います。後半が仮定に反するので `R ∉ R` です。同値の順方向だけで示せました。排中律は使いません。
"
