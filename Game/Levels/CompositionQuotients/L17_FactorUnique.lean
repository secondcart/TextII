import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 17
Title "命題16.4：写像の一意存在"

Introduction "候補、その条件、一意性の三つを与えます。"

/-- 命題16.4：写像の一意存在。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : ∃! F : Quotient s → β, f = F ∘ TextII.projection s := by
  Hint "候補を descend s f h として選びます。"
  refine ⟨TextII.descend s f h, ?_, ?_⟩
  Hint "先ほど証明した可換図式を使います。"
  exact TextII.factorExist s f h
  Hint "別の候補 H とその条件を導入します。"
  intro H hH
  Hint "一意性の補助定理を使います。"
  exact TextII.factorUniqueness s f h H hH

NewTheorem TextII.factorUniqueness

Conclusion "命題16.4の存在と一意性を完成させました。"
