import Game.Topics.Implications

World "Implications"
Level 4
Title "含意の否定を導く"

Introduction "
含意の否定は「P が成り立ち、Q が成り立たない」です。前問の含意と選言の同値、第2ワールドで証明した De Morgan の法則、二重否定の除去を順に使います。
"

/-- 含意の否定を導く。 -/
Statement (P Q : Prop) : ¬ (P → Q) ↔ (P ∧ ¬ Q) := by
  Hint (strict := true) "否定の中の含意を、「P が偽または Q が真」という選言に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.impAsOr {P} {Q}]`"
  rw [TextII.impAsOr P Q]
  Hint (strict := true) "選言の否定を、両方の否定が成り立つという連言にします。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.deMorganOr (¬ {P}) {Q}]`"
  rw [TextII.deMorganOr (¬ P) Q]
  Hint (strict := true) "P の前には否定が二つ重なっています。古典論理の二重否定除去を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Classical.not_not]`"
  rw [Classical.not_not]

NewTheorem TextII.impAsOr Classical.not_not

Conclusion "
### 紙の証明
含意を ¬P または Q と書き換える。これを否定すると De Morgan の法則で ¬¬P かつ ¬Q となる。古典論理で二重否定を取り除けば P かつ ¬Q を得る。各変形は同値である。
"
