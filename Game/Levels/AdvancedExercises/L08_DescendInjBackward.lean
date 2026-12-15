import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 8
Title "同じ値なら同値という条件から単射性"

Introduction "講座の Quotient.inductionOn による証明と同じく代表元を取ります。ゲームでは既習の商写像の全射性を利用します。"

/-- 同じ値なら同値という条件から単射性。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : ∀ a b : α, f a = f b → s.r a b) : Function.Injective (TextII.descend s f h) := by
  Hint "商型の二元と値の等号を取ります。"
  intro x y hxy
  Hint "商写像の全射性から第一の代表元を取ります。"
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  Hint "第二の代表元を取ります。"
  rcases TextII.projectionSurjective s y with ⟨b,hb⟩
  Hint "値の等号を代表元に関する式へ直します。"
  rw [← ha, ← hb] at hxy
  Hint "目標も代表元の同値類の等号に直します。"
  rw [← ha, ← hb]
  Hint "代表元の値についての等号に戻します。"
  change f a = f b at hxy
  Hint "仮定から同値関係を得て同値類の等号にします。"
  exact Quotient.sound (hf a b hxy)

NewTheorem TextII.descendInjForward

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
