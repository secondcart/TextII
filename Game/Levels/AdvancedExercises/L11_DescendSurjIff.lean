import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 11
Title "商型上の全射性の必要十分条件"

Introduction "
第10問とは逆に、`f a = y` が分かっているときは、どの類が `y` に移りますか。
"

/-- 商型上の全射性の必要十分条件。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Surjective (TextII.descend s f h) ↔ Function.Surjective f := by
  Hint "二種類の全射性が互いに導けることを示しましょう。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "商型の原像から代表元を取り出す向きは第10問です。"
  Hint (hidden := true) "入力例　`exact TextII.descendSurjForward {s} {f} {h}`"
  exact TextII.descendSurjForward s f h
  Hint "原像をその類に送る向きは、第16回の `TextII.descendSurjective` を使えます。"
  Hint (hidden := true) "入力例　`exact TextII.descendSurjective {s} {f} {h}`"
  exact TextII.descendSurjective s f h

NewTheorem TextII.descendSurjForward

Conclusion "
### 紙の証明
商型で原像があれば、その代表元を元の写像の原像にできます。逆に、元の写像の原像があれば、その類が商型での原像です。したがって二つの全射性は同値です。
"
