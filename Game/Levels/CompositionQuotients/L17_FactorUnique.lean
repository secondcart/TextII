import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 17
Title "写像の一意存在"

Introduction "
商型への射影は元を同値類に送ります。商型から写像を作るには、同じ類のどの代表元で計算しても値が等しい必要があります。

候補、その条件、一意性の三つを与えます。
"

/-- 写像の一意存在。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : ∃! F : Quotient s → β, f = F ∘ TextII.projection s := by
  Hint (strict := true) "候補を descend {s} {f} {h} として選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨TextII.descend {s} {f} {h}, ?_, ?_⟩`"
  refine ⟨TextII.descend s f h, ?_, ?_⟩
  Hint (strict := true) "先ほど証明した可換図式を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.factorExist {s} {f} {h}`"
  exact TextII.factorExist s f h
  Hint (strict := true) "別の候補 H とその条件を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro H hH`"
  intro H hH
  Hint (strict := true) "一意性の補助定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.factorUniqueness {s} {f} {h} {H} {hH}`"
  exact TextII.factorUniqueness s f h H hH

NewTheorem TextII.factorUniqueness

Conclusion "
### 紙の証明
同値な入力で値が一致することから商型上に写像を作れます。また各同値類は代表元で表せるため、その値は元の写像で決まり一意です。存在と一意性を組み合わせます。
"
