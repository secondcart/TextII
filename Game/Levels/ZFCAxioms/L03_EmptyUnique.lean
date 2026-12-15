import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 3
Title "外延性から空集合の一意性"

Introduction "EmptySpec E A は A が元を持たないという定義です。今回は空集合の存在ではなく、二つ存在するなら等しいことを証明します。"

/-- 外延性から空集合の一意性。 -/
Statement {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (hA : TextII.EmptySpec E A) (hB : TextII.EmptySpec E B) : A = B := by
  Hint "外延性を適用して、任意の元の所属条件を比較します。"
  apply hExt A B
  Hint "任意の対象 x を取ります。"
  intro x
  Hint "同値の二方向を証明します。"
  constructor
  Hint "まず x が A に属すると仮定します。"
  intro hx
  Hint "A に元がないという条件と矛盾します。"
  exact False.elim (hA x hx)
  Hint "逆方向では x が B に属すると仮定します。"
  intro hx
  Hint "B に元がないという条件と矛盾します。"
  exact False.elim (hB x hx)

NewDefinition TextII.EmptySpec

Conclusion "外延性から空集合の一意性を証明できました。"
