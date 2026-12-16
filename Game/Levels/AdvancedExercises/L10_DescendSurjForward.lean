import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 10
Title "商型上の全射性から元の全射性"

Introduction "
同値な元で同じ値を取る関数は商型上に移せます。商型で入力が等しいことは、代表元どうしが同値であることに対応します。

商写像そのものは常に全射です。
"

/-- 商型上の全射性から元の全射性。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective (TextII.descend s f h)) : Function.Surjective f := by
  Hint (strict := true) "終域の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "商型上の原像を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} {y} with ⟨x,hx⟩`"
  rcases hf y with ⟨x,hx⟩
  Hint (strict := true) "商写像の全射性から代表元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.projectionSurjective {s} {x} with ⟨a,ha⟩`"
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  Hint (strict := true) "代表元に関する等式に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {ha}] at {hx}`"
  rw [← ha] at hx
  Hint (strict := true) "元の写像の原像が得られました。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{a},{hx}⟩`"
  exact ⟨a,hx⟩

NewTheorem TextII.descendInjIff

Conclusion "
### 証明を振り返る
誘導写像で指定された値に写る類を取り、その代表元を一つ選びます。その代表元がもとの写像で同じ値を与える原像になります。
"
