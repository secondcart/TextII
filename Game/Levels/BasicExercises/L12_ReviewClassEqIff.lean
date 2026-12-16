import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 12
Title "同値類の等号と同値関係"

Introduction "
第11ワールドの eqClass を再利用します。商型の等号ではなく、集合としての同値類の等号です。
"

/-- 同値類の等号と同値関係。 -/
Statement {α : Type*} (r : α → α → Prop) (hr : Equivalence r) (a b : α) : TextII.eqClass r a = TextII.eqClass r b ↔ r a b := by
  Hint (strict := true) "同値を二方向に分けます。最初は `TextII.eqClass {r} {a} = TextII.eqClass {r} {b} → {r} {a} {b}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "同値類が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "反射性から代表元は自身の同値類に属します。"
  Hint (hidden := true) (strict := true) "入力例　`have ha : {a} ∈ TextII.eqClass {r} {a} := {hr}.refl {a}`"
  have ha : a ∈ TextII.eqClass r a := hr.refl a
  Hint (strict := true) "同値類の等号で所属を書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h}] at {ha}`"
  rw [h] at ha
  Hint (strict := true) "定義を展開すると求める関係です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {ha}`"
  exact ha
  Hint (strict := true) "代表元が同値であると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hab`"
  intro hab
  Hint (strict := true) "集合の外延性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "同値を二方向に分けます。最初は `{x} ∈ TextII.eqClass {r} {a} → {x} ∈ TextII.eqClass {r} {b}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左の同値類への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hxa`"
  intro hxa
  Hint (strict := true) "目標は `{x} ∈ TextII.eqClass {r} {b}` です。推移性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hr}.trans {hxa} {hab}`"
  exact hr.trans hxa hab
  Hint (strict := true) "右の同値類への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hxb`"
  intro hxb
  Hint (strict := true) "対称性と推移性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hr}.trans {hxb} ({hr}.symm {hab})`"
  exact hr.trans hxb (hr.symm hab)

NewTheorem TextII.imagePreimageIffSurjective

Conclusion "
### 紙の証明
同値類が等しければ、一方の代表元は反射性から自分の類に入り、したがって他方の類にも入る。逆に代表元が同値なら、対称性と推移性によって一方の類の元は他方にも入る。よって二つの類は等しい。
"
