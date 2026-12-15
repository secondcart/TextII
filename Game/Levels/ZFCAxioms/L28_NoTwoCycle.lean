import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 28
Title "演習23.1(3)：二つの集合の所属循環は存在しない"

Introduction "正則性を二元集合 C に適用して、どちらの元も C と交わってしまうことから矛盾を導きます。x と y が異なるという仮定は不要です。"

/-- 演習23.1(3)：二つの集合の所属循環は存在しない。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x y : U) : ¬ (E x y ∧ E y x) := by
  Hint "互いに所属すると仮定します。"
  intro h
  Hint "二つの所属を取り出します。"
  rcases h with ⟨hxy, hyx⟩
  Hint "対の公理で x と y からなる C を作ります。"
  rcases hPair x y with ⟨C, hC⟩
  Hint "x が C に属することを示します。"
  have hxC : E x C := (hC x).mpr (Or.inl rfl)
  Hint "y が C に属することを示します。"
  have hyC : E y C := (hC y).mpr (Or.inr rfl)
  Hint "C に共通の元を持たない元 z を得ます。"
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  Hint "z は x または y です。"
  rcases (hC z).mp hzC with hzx | hzy
  Hint "第一の場合、z を x に置き換えます。"
  subst z
  Hint "y が x と C の両方に属するため矛盾します。"
  exact hz y hyx hyC
  Hint "第二の場合、z を y に置き換えます。"
  subst z
  Hint "x が y と C の両方に属するため矛盾します。"
  exact hz x hxy hxC

NewTheorem TextII.noSelfMembership

Conclusion "演習23.1(3)：二つの集合の所属循環は存在しないを証明できました。"
