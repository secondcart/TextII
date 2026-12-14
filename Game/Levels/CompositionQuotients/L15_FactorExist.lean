import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 15
Title "命題16.4：商集合を通る写像の存在"

Introduction "可換図式 f = F ∘ projection s を、具体的な候補 F = descend s f h について確認します。"

/-- 命題16.4：商集合を通る写像の存在。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : f = TextII.descend s f h ∘ TextII.projection s := by
  Hint "写像の外延性を使い、任意の入力 a に対する等号に帰着します。"
  funext a
  Hint "両辺は商型の計算規則により等しくなります。"
  rfl

NewTheorem TextII.descendOnRep

Conclusion "元の写像を商写像との合成で表せました。"
