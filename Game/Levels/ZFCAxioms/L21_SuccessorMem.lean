import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 21
Title "集合論的後者：元の集合自身が属する"

Introduction "集合論的後者：元の集合自身が属する。どの仮定が必要かを確認しながら証明しましょう。"

/-- 集合論的後者：元の集合自身が属する。 -/
Statement {U : Type*} (E : U → U → Prop) (x s : U) (hs : TextII.SuccessorSpec E x s) : E x s := by
  Hint "後者の所属条件の逆方向を使います。"
  apply (hs x).mpr
  Hint "右側の等号 x = x を示します。"
  right
  Hint "反射律で証明できます。"
  rfl

NewDefinition TextII.SuccessorSpec

Conclusion "集合論的後者：元の集合自身が属するを証明できました。"
