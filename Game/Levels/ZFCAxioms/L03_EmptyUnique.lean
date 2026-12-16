import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 3
Title "外延性から空集合の一意性"

Introduction "
EmptySpec E A は A が元を持たないという定義です。今回は空集合の存在ではなく、二つ存在するなら等しいことを証明します。
"

/-- 外延性から空集合の一意性。 -/
Statement {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (hA : TextII.EmptySpec E A) (hB : TextII.EmptySpec E B) : A = B := by
  Hint (strict := true) "外延性を適用して、任意の元の所属条件を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hExt} {A} {B}`"
  apply hExt A B
  Hint (strict := true) "任意の対象 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "同値を二方向に分けます。最初は `{E} {x} {A} → {E} {x} {B}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "包含を示す向きの出発点に、{x} が属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "{A} に元がないという条件と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim ({hA} {x} {hx})`"
  exact False.elim (hA x hx)
  -- 第4手と共通のヒント（変数名はゴールに合わせて表示）
  intro hx
  -- 第5手と共通のヒント（変数名はゴールに合わせて表示）
  exact False.elim (hB x hx)

NewDefinition TextII.EmptySpec

Conclusion "
### 証明を振り返る
二つの空集合のどちらにも元はありません。任意の元について所属条件はともに偽なので同値となり、外延性から空集合は一意です。
"
