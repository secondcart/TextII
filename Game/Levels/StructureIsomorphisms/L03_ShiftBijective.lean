import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 3
Title "全単射の情報を取り出す"

Introduction "Equiv は写像・逆写像・二つの逆写像の性質をまとめた型です。"

/-- 全単射の情報を取り出す。 -/
Statement : Function.Bijective TextII.shiftEquiv := by
  Hint "Equiv から単射性と全射性を得ます。"
  constructor
  Hint "単射性です。"
  exact TextII.shiftEquiv.injective
  Hint "全射性です。"
  exact TextII.shiftEquiv.surjective

NewDefinition TextII.shiftEquiv
NewTheorem TextII.shiftRightInv

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
