import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 27
Title "対と正則性から自己所属の不存在"

Introduction "Russell の逆理には正則性は不要でした。今回は一般の自己所属の不存在を対と正則性の仮定から証明します。"

/-- 対と正則性から自己所属の不存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) (x : U) : ¬ E x x := by
  Hint "x が自身に属すると仮定します。"
  intro hxx
  Hint "唯一の元が x である対象 C を作ります。"
  rcases TextII.singletonExists E hPair x with ⟨C, hC⟩
  Hint "x は C の元です。"
  have hxC : E x C := (hC x).mpr rfl
  Hint "C は非空なので正則性を適用します。"
  rcases hFound C ⟨x, hxC⟩ with ⟨z, hzC, hz⟩
  Hint "C の元 z は x に等しいと分かります。"
  have hzx : z = x := (hC z).mp hzC
  Hint "z を x に置き換えます。"
  subst z
  Hint "x が x と C の両方に属し矛盾します。"
  exact hz x hxx hxC

NewTheorem TextII.singletonExists TextII.foundationWitness

Conclusion "対と正則性から自己所属の不存在を証明できました。"
