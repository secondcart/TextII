import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 30
Title "正則性：すべての元に内部の先行元があることは不可能"

Introduction "有限の循環を一つの集合にまとめられれば、どの元にもその集合内の先行元が存在します。この一般的な矛盾の形を証明します。"

/-- 正則性：すべての元に内部の先行元があることは不可能。 -/
Statement {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (A : U) (hA : ∃ x : U, E x A) (hPred : ∀ x : U, E x A → ∃ y : U, E y A ∧ E y x) : False := by
  Hint "正則性から A と共通の元を持たない x を取ります。"
  rcases hFound A hA with ⟨x, hxA, hx⟩
  Hint "追加仮定では x にも A 内の先行元 y が存在します。"
  rcases hPred x hxA with ⟨y, hyA, hyx⟩
  Hint "y が x と A の両方に属して矛盾します。"
  exact hx y hyx hyA

NewTheorem TextII.noTwoCycleExists

Conclusion "正則性：すべての元に内部の先行元があることは不可能を証明できました。"
