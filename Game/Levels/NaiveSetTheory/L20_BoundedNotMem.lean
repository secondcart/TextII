import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 20
Title "R(A) は A の元にはならない"

Introduction "
第19問で追加した `R ∈ A` は、第10問と同じ同値を生みました。この追加の仮定について何が言えますか。
"

/-- R(A) は A の元にはならない。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R A := by
  Hint "否定を示すため、`{R}` が調べる範囲 `{A}` の元だと仮定しましょう。"
  Hint (hidden := true) "入力例　`intro hRA`"
  intro hRA
  Hint (strict := true) "第19問に `{hR}` と `{hRA}` を渡し、自己所属についての同値を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hi : {E} {R} {R} ↔ ¬ {E} {R} {R} := TextII.boundedRussellIff {E} {A} {R} {hR} {hRA}`"
  have hi : E R R ↔ ¬ E R R := TextII.boundedRussellIff E A R hR hRA
  Hint "第21回第5問の `P` に自己所属を当てはめると、`{hi}` を否定できます。"
  Hint (hidden := true) "入力例　`exact TextII.cantorNotIffNot ({E} {R} {R}) {hi}`"
  exact TextII.cantorNotIffNot (E R R) hi

NewTheorem TextII.boundedRussellNotMem
DisabledTheorem TextII.boundedRussellNotMem

Conclusion "
### 紙の証明
`R ∈ A` と仮定します。第19問により `R ∈ R ↔ R ∉ R` です。順方向から自己所属を否定でき、逆方向から自己所属が得られるので矛盾します。したがって `R ∉ A` です。排中律を使わず、追加した仮定だけを退けました。
"
