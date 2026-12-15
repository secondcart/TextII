import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 8
Title "対と和集合の公理から二集合の和の存在"

Introduction "和集合公理は集合族に適用します。二集合の和を作るには、対の公理でまず集合族を作る必要があります。"

/-- 対と和集合の公理から二集合の和の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hPair : TextII.PairAxiom E) (hUnion : TextII.UnionAxiom E) (A B : U) : ∃ S : U, ∀ x : U, E x S ↔ E x A ∨ E x B := by
  Hint "まず A と B からなる集合族 C を作ります。"
  rcases hPair A B with ⟨C, hC⟩
  Hint "次に和集合公理を C に適用します。"
  rcases hUnion C with ⟨S, hS⟩
  Hint "S を和集合の証人とします。"
  refine ⟨S, ?_⟩
  Hint "任意の対象 x の所属条件を証明します。"
  intro x
  Hint "同値の二方向を証明します。"
  constructor
  Hint "S への所属を仮定します。"
  intro hx
  Hint "第6問の順方向を使います。"
  exact TextII.binaryUnionForward E A B C S x hC hS hx
  Hint "A または B への所属を仮定します。"
  intro hx
  Hint "第7問の逆方向を使います。"
  exact TextII.binaryUnionBackward E A B C S x hC hS hx

NewDefinition TextII.UnionAxiom
NewTheorem TextII.binaryUnionForward TextII.binaryUnionBackward

Conclusion "対と和集合の公理から二集合の和の存在を証明できました。"
