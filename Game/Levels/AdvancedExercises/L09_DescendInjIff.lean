import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 9
Title "商型上の単射性の必要十分条件"

Introduction "
`f` の値が代表元によらないという条件 `h` に、どの向きの含意を加えると商型上で単射になりますか。
"

/-- 商型上の単射性の必要十分条件。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Injective (TextII.descend s f h) ↔ (∀ a b : α, f a = f b → s.r a b) := by
  Hint "単射性が必要な向きと、単射性を結論とする向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "値の等号から代表元の同値性を導いた第7問を使います。"
  Hint (hidden := true) "入力例　`exact TextII.descendInjForward {s} {f} {h}`"
  exact TextII.descendInjForward s f h
  Hint "第8問では、代表元についての条件からどの性質を示しましたか。"
  Hint (hidden := true) "入力例　`exact TextII.descendInjBackward {s} {f} {h}`"
  exact TextII.descendInjBackward s f h

NewTheorem TextII.descendInjBackward

Conclusion "
### 紙の証明
仮定 `h` は、同じ類の元が同じ値に移ることを保証します。第7・8問によれば、商型上で単射になる必要十分条件は、同じ値に移る元が必ず同じ類に入ることです。
"
