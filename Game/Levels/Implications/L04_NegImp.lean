import Game.Topics.Implications

World "Implications"
Level 4
Title "含意の否定を導く"

Introduction "
含意の否定は「P が成り立ち、Q が成り立たない」です。前問の含意と選言の同値、第2ワールドで証明した De Morgan の法則、二重否定の除去を順に使います。
"

/-- 含意の否定を導く。表示された命題を証明してください。 -/
Statement (P Q : Prop) : ¬ (P → Q) ↔ (P ∧ ¬ Q) := by
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [TextII.impAsOr P Q]` で含意を選言にします。"
  rw [TextII.impAsOr P Q]
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [TextII.deMorganOr (¬ P) Q]` で選言の否定を連言にします。"
  rw [TextII.deMorganOr (¬ P) Q]
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Classical.not_not]` で二重否定を取り除きます。"
  rw [Classical.not_not]

NewTheorem TextII.impAsOr Classical.not_not

Conclusion "
反例とは仮定を満たし結論を満たさない例です。最後の二重否定の除去と最初の同値には古典論理を用いています。
"
