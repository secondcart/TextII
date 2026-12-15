import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 12
Title "演習28.5：同値類の等号と同値関係"

Introduction "第11ワールドの eqClass を再利用します。商型の等号ではなく、集合としての同値類の等号です。"

/-- 演習28.5：同値類の等号と同値関係。 -/
Statement {α : Type*} (r : α → α → Prop) (hr : Equivalence r) (a b : α) : TextII.eqClass r a = TextII.eqClass r b ↔ r a b := by
  Hint "二方向に分けます。"
  constructor
  Hint "同値類が等しいと仮定します。"
  intro h
  Hint "反射性から代表元は自身の同値類に属します。"
  have ha : a ∈ TextII.eqClass r a := hr.refl a
  Hint "同値類の等号で所属を書き換えます。"
  rw [h] at ha
  Hint "定義を展開すると求める関係です。"
  exact ha
  Hint "代表元が同値であると仮定します。"
  intro hab
  Hint "集合の外延性を使います。"
  ext x
  Hint "所属条件を展開します。"
  change r x a ↔ r x b
  Hint "二方向を示します。"
  constructor
  Hint "左の同値類への所属を仮定します。"
  intro hxa
  Hint "推移性を利用します。"
  exact hr.trans hxa hab
  Hint "右の同値類への所属を仮定します。"
  intro hxb
  Hint "対称性と推移性を利用します。"
  exact hr.trans hxb (hr.symm hab)

NewTheorem TextII.imagePreimageIffSurjective

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
