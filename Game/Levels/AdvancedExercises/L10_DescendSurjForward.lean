import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 10
Title "商型上の全射性から元の全射性"

Introduction "商写像そのものは常に全射です。"

/-- 商型上の全射性から元の全射性。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective (TextII.descend s f h)) : Function.Surjective f := by
  Hint "終域の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "商型上の原像を選びます。"
  Hint (hidden := true) "入力例：`rcases hf y with ⟨x,hx⟩`。変数名は画面に合わせてください。"
  rcases hf y with ⟨x,hx⟩
  Hint "商写像の全射性から代表元を取ります。"
  Hint (hidden := true) "入力例：`rcases TextII.projectionSurjective s x with ⟨a,ha⟩`。変数名は画面に合わせてください。"
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  Hint "代表元に関する等式に直します。"
  Hint (hidden := true) "入力例：`rw [← ha] at hx`。変数名は画面に合わせてください。"
  rw [← ha] at hx
  Hint "元の写像の原像が得られました。"
  Hint (hidden := true) "入力例：`exact ⟨a,hx⟩`。変数名は画面に合わせてください。"
  exact ⟨a,hx⟩

NewTheorem TextII.descendInjIff

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 終域の任意の元を取ります。 Lean：`intro y`\n2. 仮定を分解し、必要な証人や条件を取り出す。 商型上の原像を選びます。 Lean：`rcases hf y with ⟨x,hx⟩`\n3. 仮定を分解し、必要な証人や条件を取り出す。 商写像の全射性から代表元を取ります。 Lean：`rcases TextII.projectionSurjective s x with ⟨a,ha⟩`\n4. 等式または同値を用いて書き換える。 代表元に関する等式に直します。 Lean：`rw [← ha] at hx`\n5. 得られた証明を現在の結論に適用する。 元の写像の原像が得られました。 Lean：`exact ⟨a,hx⟩`"
