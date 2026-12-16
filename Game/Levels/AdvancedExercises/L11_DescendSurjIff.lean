import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 11
Title "商型上の全射性の必要十分条件"

Introduction "
同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

商型に移っても写像が到達する値は変わりません。
"

/-- 商型上の全射性の必要十分条件。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Surjective (TextII.descend s f h) ↔ Function.Surjective f := by
  Hint (strict := true) "同値の二方向を示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "直前の結果を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.descendSurjForward {s} {f} {h}`"
  exact TextII.descendSurjForward s f h
  Hint (strict := true) "第16ワールドの逆方向の定理を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.descendSurjective {s} {f} {h}`"
  exact TextII.descendSurjective s f h

NewTheorem TextII.descendSurjForward

Conclusion "
### 紙の証明
商上の写像が全射なら、任意の出力に対して原像となる類の代表元を選べば元の写像の原像になる。逆に元の写像の原像があれば、その同値類が商上の原像である。
"
