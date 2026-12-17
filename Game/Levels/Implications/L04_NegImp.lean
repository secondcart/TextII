import Game.Topics.Implications

World "Implications"
Level 4
Title "含意の否定を導く"

Introduction "
「`P` ならば `Q`」への反例では、前提と結論のどちらが真になるでしょうか。第3問の含意と選言の同値、第2回で証明した選言の否定に関する De Morgan の法則、二重否定の除去を順に使います。
"

/-- 含意の否定を導く。 -/
Statement (P Q : Prop) : ¬ (P → Q) ↔ (P ∧ ¬ Q) := by
  Hint "否定の中の含意を、「P が偽または Q が真」という選言に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.impAsOr {P} {Q}]`"
  rw [TextII.impAsOr P Q]
  Hint "選言の否定を、両方の否定が成り立つという連言にします。"
  Hint (hidden := true) "入力例　`rw [TextII.deMorganOr (¬ {P}) {Q}]`"
  rw [TextII.deMorganOr (¬ P) Q]
  Hint "P の前には否定が二つ重なっています。古典論理の二重否定除去を使います。"
  Hint (hidden := true) "入力例　`rw [Classical.not_not]`"
  rw [Classical.not_not]

NewTheorem TextII.impAsOr Classical.not_not

Conclusion "
### 紙の証明
含意を選言に書き換えると、`¬ (P → Q)` は `¬ (¬ P ∨ Q)` と同値です。De Morgan の法則を使うと `¬ ¬ P ∧ ¬ Q` になります。古典論理で二重否定を取り除くと `P ∧ ¬ Q` を得ます。つまり反例では前提が真で、結論が偽です。
"
