import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 1
Title "集合自身は後者に属する"

Introduction "
前のワールドの SuccessorSpec は一つの後者の条件です。SuccMapSpec はそれを全入力に要求します。E は抽象的な所属関係です。
"

/-- 集合自身は後者に属する。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x : U) : E x (s x) := by
  Hint (strict := true) "後者の所属条件の逆方向を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply ({hs} {x} {x}).mpr`"
  apply (hs x x).mpr
  Hint (strict := true) "元の集合自身に等しいことを示します。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "{x} は {x} に等しいです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.SuccMapSpec

Conclusion "
### 証明を振り返る
集合 x の後者は、もとの元に x 自身を加えた集合です。したがって x は自分の後者の元になります。
"
