import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 10
Title "冪集合公理：集合自身は冪集合の元"

Introduction "
A と B をまず一つの対にまとめてから、その元の中身を集めます。和集合と冪集合では、元を一段下りるのか、部分集合を一つの元と見るのかが違います。

冪集合公理から P と所属条件を得ます。
"

/-- 冪集合公理：集合自身は冪集合の元。 -/
Statement {U : Type*} (E : U → U → Prop) (hPower : TextII.PowerAxiom E) (A : U) : ∃ P : U, (∀ B : U, E B P ↔ TextII.ObjectSubset E B A) ∧ E A P := by
  Hint (strict := true) "冪集合公理から P と所属条件を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hPower} {A} with ⟨P, hP⟩`"
  rcases hPower A with ⟨P, hP⟩
  Hint (strict := true) "{P} とその所属条件を保持し、残る所属を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{P}, {hP}, ?_⟩`"
  refine ⟨P, hP, ?_⟩
  Hint (strict := true) "{A} への冪集合の所属を部分集合の条件に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply ({hP} {A}).mpr`"
  apply (hP A).mpr
  Hint (strict := true) "集合自身は自身の部分集合です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.objectSubsetRefl {E} {A}`"
  exact TextII.objectSubsetRefl E A

NewDefinition TextII.PowerAxiom
NewTheorem TextII.objectSubsetRefl

Conclusion "
### 証明を振り返る
集合 A は自身の部分集合です。冪集合公理で得た対象の所属条件を A 自身に適用すれば、A がその元だと分かります。
"
