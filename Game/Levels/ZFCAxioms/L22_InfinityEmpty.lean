import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 22
Title "無限公理から空集合の存在"

Introduction "この定式化の無限公理は空集合の存在を内部に含みます。I が自然数全体そのものだとは主張していません。"

/-- 無限公理から空集合の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ e : U, TextII.EmptySpec E e := by
  Hint "帰納的な対象 I と空集合 e、三つの条件を取り出します。"
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  Hint "e と元がないという条件を使います。"
  exact ⟨e, he⟩

NewDefinition TextII.InfinityAxiom
NewTheorem TextII.successorSelfMem

Conclusion "無限公理から空集合の存在を証明できました。"
