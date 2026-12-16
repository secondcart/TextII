import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 17
Title "命題16.4：写像の一意存在"

Introduction "候補、その条件、一意性の三つを与えます。"

/-- 命題16.4：写像の一意存在。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : ∃! F : Quotient s → β, f = F ∘ TextII.projection s := by
  Hint "候補を descend s f h として選びます。"
  Hint (hidden := true) "入力例：`refine ⟨TextII.descend s f h, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨TextII.descend s f h, ?_, ?_⟩
  Hint "先ほど証明した可換図式を使います。"
  Hint (hidden := true) "入力例：`exact TextII.factorExist s f h`。変数名は画面に合わせてください。"
  exact TextII.factorExist s f h
  Hint "別の候補 H とその条件を導入します。"
  Hint (hidden := true) "入力例：`intro H hH`。変数名は画面に合わせてください。"
  intro H hH
  Hint "一意性の補助定理を使います。"
  Hint (hidden := true) "入力例：`exact TextII.factorUniqueness s f h H hH`。変数名は画面に合わせてください。"
  exact TextII.factorUniqueness s f h H hH

NewTheorem TextII.factorUniqueness

Conclusion "命題16.4の存在と一意性を完成させました。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 候補を descend s f h として選びます。 Lean：`refine ⟨TextII.descend s f h, ?_, ?_⟩`\n2. 得られた証明を現在の結論に適用する。 先ほど証明した可換図式を使います。 Lean：`exact TextII.factorExist s f h`\n3. 仮定を置くか、任意の対象を固定する。 別の候補 H とその条件を導入します。 Lean：`intro H hH`\n4. 得られた証明を現在の結論に適用する。 一意性の補助定理を使います。 Lean：`exact TextII.factorUniqueness s f h H hH`"
