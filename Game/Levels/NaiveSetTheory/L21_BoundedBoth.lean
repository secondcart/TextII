import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 21
Title "R(A) ⊆ A と R(A) ∉ A は両立する"

Introduction "
第17問と第20問を並べます。「`R` の元がすべて `A` に入る」と「`R` が `A` に入る」では、調べる対象がどう違いますか。
"

/-- R(A) ⊆ A と R(A) ∉ A は両立する。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A ∧ ¬ E R A := by
  Hint "連言の左側は包含、右側は所属の否定です。二つのゴールに分けましょう。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "第17問を使って、`{R}` の各元の所属を `{A}` に移します。"
  Hint (hidden := true) "入力例　`exact TextII.boundedRussellSubset {E} {A} {R} {hR}`"
  exact TextII.boundedRussellSubset E A R hR
  Hint "今度は `{R}` 自身についての主張です。第20問を同じ条件に適用しましょう。"
  Hint (hidden := true) "入力例　`exact TextII.boundedRussellNotMem {E} {A} {R} {hR}`"
  exact TextII.boundedRussellNotMem E A R hR

NewTheorem TextII.boundedRussellBoth
DisabledTheorem TextII.boundedRussellBoth

Conclusion "
### 紙の証明
`x ∈ R` なら、限定条件の前半から `x ∈ A` です。したがって `R ⊆ A` です。一方、`R` 自身が `A` に属すると、第20問で見た矛盾が生じます。よって `R ∉ A` です。包含は `R` の元について、所属は `R` 自身について述べています。

### 紙で考える課題
`A = {∅, {∅}}` とします。`A` の元を一つずつ調べて `R(A) = {x ∈ A | x ∉ x}` を求め、`R(A) ⊆ A` と `R(A) ∉ A` を確かめてください。

第22〜25問の二対象の模型では、出発点に何が入っていますか。ここでの `A` と同じものを表しているかも比べましょう。
"
