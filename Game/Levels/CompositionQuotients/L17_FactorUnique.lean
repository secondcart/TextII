import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 17
Title "写像の一意存在"

Introduction "
第15問で候補が条件を満たし、第16問で他の候補もそれに一致すると分かりました。`∃!` の証明には、この二つの証明と何を渡せばよいでしょうか。
"

/-- 写像の一意存在。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : ∃! F : Quotient s → β, f = F ∘ TextII.projection s := by
  Hint "第15問で合成の条件を満たした写像はどれですか。"
  Hint (hidden := true) "入力例　`refine ⟨TextII.descend {s} {f} {h}, ?_, ?_⟩`"
  refine ⟨TextII.descend s f h, ?_, ?_⟩
  Hint "第15問の等号で存在の条件を確かめます。"
  Hint (hidden := true) "入力例　`exact TextII.factorExist {s} {f} {h}`"
  exact TextII.factorExist s f h
  Hint "別の候補 H とその条件を導入します。"
  Hint (hidden := true) "入力例　`intro H hH`"
  intro H hH
  Hint "一意性の補助定理を使います。"
  Hint (hidden := true) "入力例　`exact TextII.factorUniqueness {s} {f} {h} {H} {hH}`"
  exact TextII.factorUniqueness s f h H hH

NewTheorem TextII.factorUniqueness

Conclusion "
### 紙の証明
同値な入力で値が一致することから商型上に写像を作れます。また各同値類は代表元で表せるため、その値は元の写像で決まり一意です。存在と一意性を組み合わせます。
"
