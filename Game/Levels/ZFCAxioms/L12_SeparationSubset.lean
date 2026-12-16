import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 12
Title "分出で作られた対象は出発点の部分集合"

Introduction "
分出では出発点 A が不可欠です。SeparationFor は一つの述語に関する高階論理の教材用表現であり、一階の公理図式そのものではありません。
"

/-- 分出で作られた対象は出発点の部分集合。 -/
Statement {U : Type*} (E : U → U → Prop) (P : U → Prop) (A : U) (hSep : TextII.SeparationFor E P) : ∃ B : U, TextII.ObjectSubset E B A ∧ (∀ x : U, E x B ↔ E x A ∧ P x) := by
  Hint (strict := true) "分出の仮定から B と所属条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hSep} {A} with ⟨B, hB⟩`"
  rcases hSep A with ⟨B, hB⟩
  Hint (strict := true) "{B} の所属条件を保持し、部分集合であることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{B}, ?_, {hB}⟩`"
  refine ⟨B, ?_, hB⟩
  Hint (strict := true) "{B} の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "連言の第一成分が {A} への所属です。"
  Hint (hidden := true) (strict := true) "入力例　`exact (({hB} {x}).mp {hx}).1`"
  exact ((hB x).mp hx).1

NewDefinition TextII.SeparationFor
NewTheorem TextII.typedSeparation

Conclusion "
### 証明を振り返る
分出の条件には出発点の集合への所属が含まれます。したがってどの述語で分出しても、得られる対象は元の集合の部分集合です。
"
