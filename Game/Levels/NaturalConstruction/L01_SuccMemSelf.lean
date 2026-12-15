import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 1
Title "集合自身は後者に属する"

Introduction "前のワールドの SuccessorSpec は一つの後者の条件です。SuccMapSpec はそれを全入力に要求します。E は抽象的な所属関係です。"

/-- 集合自身は後者に属する。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x : U) : E x (s x) := by
  Hint "後者の所属条件の逆方向を使います。"
  apply (hs x x).mpr
  Hint "元の集合自身に等しいことを示します。"
  right
  Hint "x は x に等しいです。"
  rfl

NewDefinition TextII.SuccMapSpec

Conclusion "集合自身は後者に属するを証明できました。"
