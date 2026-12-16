import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 15
Title "命題16.4：商集合を通る写像の存在"

Introduction "可換図式 f = F ∘ projection s を、具体的な候補 F = descend s f h について確認します。"

/-- 命題16.4：商集合を通る写像の存在。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : f = TextII.descend s f h ∘ TextII.projection s := by
  Hint "写像の外延性を使い、任意の入力 a に対する等号に帰着します。"
  Hint (hidden := true) "入力例：`funext a`。変数名は画面に合わせてください。"
  funext a
  Hint "両辺は商型の計算規則により等しくなります。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewTheorem TextII.descendOnRep

Conclusion "元の写像を商写像との合成で表せました。\n\n### 証明の流れとLeanの対応\n1. 任意の入力での値の一致を示す。 写像の外延性を使い、任意の入力 a に対する等号に帰着します。 Lean：`funext a`\n2. 両辺が定義上等しいことを確認する。 両辺は商型の計算規則により等しくなります。 Lean：`rfl`"
