import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 7
Title "商型上の単射性から同値関係を得る"

Introduction "写像が同じ値を取る元を同値類で区別できないことを示します。"

/-- 商型上の単射性から同値関係を得る。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Injective (TextII.descend s f h)) : ∀ a b : α, f a = f b → s.r a b := by
  Hint "任意の二元と値の等号を取ります。"
  intro a b hab
  Hint "値の等号を商型上の写像についての等号に直します。"
  have he : TextII.descend s f h (TextII.projection s a) = TextII.descend s f h (TextII.projection s b) := hab
  Hint "単射性で同値類の等号を得ます。"
  have hq := hf he
  Hint "代表元の同値関係に戻します。"
  exact Quotient.exact hq

NewTheorem TextII.reviewDescendMk

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
