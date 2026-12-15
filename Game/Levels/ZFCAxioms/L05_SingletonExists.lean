import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 5
Title "対の公理から一元集合の存在"

Introduction "対の公理から一元集合の存在。どの仮定が必要かを確認しながら証明しましょう。"

/-- 対の公理から一元集合の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (a : U) : ∃ C : U, ∀ x : U, E x C ↔ x = a := by
  Hint "同じ対象 a を二回指定します。"
  rcases hPair a a with ⟨C, hC⟩
  Hint "得られた C を証人とします。"
  refine ⟨C, ?_⟩
  Hint "任意の対象の所属条件を確認します。"
  intro x
  Hint "同値を二方向に分けます。"
  constructor
  Hint "C に属する場合を考えます。"
  intro hx
  Hint "いずれの選言も x = a です。"
  rcases (hC x).mp hx with ha | ha
  Hint "第一の場合の等号を使います。"
  exact ha
  Hint "第二の場合も同じ等号です。"
  exact ha
  Hint "逆方向では x = a を仮定します。"
  intro hx
  Hint "対の所属条件の逆方向を適用します。"
  exact (hC x).mpr (Or.inl hx)

NewTheorem TextII.pairMembers

Conclusion "対の公理から一元集合の存在を証明できました。"
