import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 9
Title "商型上の単射性の必要十分条件"

Introduction "
同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

well-definedness と単射性の条件を区別しましょう。
"

/-- 商型上の単射性の必要十分条件。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Injective (TextII.descend s f h) ↔ (∀ a b : α, f a = f b → s.r a b) := by
  Hint (strict := true) "二方向の証明を組み合わせます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "単射性から同値関係を得る方向です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.descendInjForward {s} {f} {h}`"
  exact TextII.descendInjForward s f h
  Hint (strict := true) "同値関係から単射性を得る方向です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.descendInjBackward {s} {f} {h}`"
  exact TextII.descendInjBackward s f h

NewTheorem TextII.descendInjBackward

Conclusion "
### 紙の証明
商上の写像が単射なら、等しい値を持つ二元の同値類は等しいから代表元は同値である。逆に同じ値なら同値と仮定すると、像が等しい二つの類の代表元は同値なので類が一致し、単射性が従う。
"
