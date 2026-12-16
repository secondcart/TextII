import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 21
Title "集合論的後者：元の集合自身が属する"

Introduction "
空集合を含み、A を含めばその後者 A ∪ {A} も含む集合を考えます。無限公理が与える対象と、そこから分出する対象を区別します。

後者の所属条件の逆方向を使います。
"

/-- 集合論的後者：元の集合自身が属する。 -/
Statement {U : Type*} (E : U → U → Prop) (x s : U) (hs : TextII.SuccessorSpec E x s) : E x s := by
  Hint (strict := true) "後者の所属条件の逆方向を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply ({hs} {x}).mpr`"
  apply (hs x).mpr
  Hint (strict := true) "右側の等号 {x} = {x} を示します。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "反射律で証明できます。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.SuccessorSpec

Conclusion "
### 証明を振り返る
集合 x の後者は x の元に加えて x 自身を元として持ちます。x が空でも、この新たな一元の所属は必ず成立します。
"
