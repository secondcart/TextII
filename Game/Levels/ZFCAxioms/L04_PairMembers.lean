import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 4
Title "対の公理：二つの元を集める"

Introduction "対の公理が作るのは順序対ではなく、a と b を元として持つ集合です。"

/-- 対の公理：二つの元を集める。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a b : U) : ∃ C : U, E a C ∧ E b C := by
  Hint "対の公理から対象 C と所属条件を取り出します。"
  rcases hPair a b with ⟨C, hC⟩
  Hint "C を証人として選びます。"
  refine ⟨C, ?_⟩
  Hint "二つの所属を証明します。"
  constructor
  Hint "a は左側の等号を満たします。"
  exact (hC a).mpr (Or.inl rfl)
  Hint "b は右側の等号を満たします。"
  exact (hC b).mpr (Or.inr rfl)

NewDefinition TextII.PairAxiom

Conclusion "対の公理：二つの元を集めるを証明できました。"
