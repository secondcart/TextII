import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 8
Title "同じ値なら同値という条件から単射性"

Introduction "
このゲームの Quotient.inductionOn による証明と同じく代表元を取ります。ゲームでは既習の商写像の全射性を利用します。
"

/-- 同じ値なら同値という条件から単射性。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : ∀ a b : α, f a = f b → s.r a b) : Function.Injective (TextII.descend s f h) := by
  Hint (strict := true) "商型の二元と値の等号を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x y hxy`"
  intro x y hxy
  Hint (strict := true) "商写像の全射性から第一の代表元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.projectionSurjective {s} {x} with ⟨a,ha⟩`"
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  Hint (strict := true) "第二の代表元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.projectionSurjective {s} {y} with ⟨b,hb⟩`"
  rcases TextII.projectionSurjective s y with ⟨b,hb⟩
  Hint (strict := true) "値の等号を代表元に関する式へ直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {ha}, ← {hb}] at {hxy}`"
  rw [← ha, ← hb] at hxy
  Hint (strict := true) "目標も代表元の同値類の等号に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {ha}, ← {hb}]`"
  rw [← ha, ← hb]
  Hint (strict := true) "仮定から同値関係を得て同値類の等号にします。"
  Hint (hidden := true) (strict := true) "入力例　`exact Quotient.sound ({hf} {a} {b} {hxy})`"
  exact Quotient.sound (hf a b hxy)

NewTheorem TextII.descendInjForward

Conclusion "
### 証明を振り返る
二つの類の代表元を取り、誘導写像の値の一致をもとの写像の値の一致に戻します。仮定から代表元は同値なので二つの類は等しくなります。
"
