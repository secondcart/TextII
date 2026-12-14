import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 16
Title "命題16.4：商集合を通る写像の一意性"

Introduction "別の候補 H が同じ合成を満たすと仮定します。商写像の全射性がすべての値を決めます。"

/-- 命題16.4：商集合を通る写像の一意性。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (H : Quotient s → β) (hH : f = H ∘ TextII.projection s) : H = TextII.descend s f h := by
  Hint "任意の商型の元 q における値を比較します。"
  funext q
  Hint "商写像の全射性を利用して代表元を得ます。"
  rcases TextII.projectionSurjective s q with ⟨a, ha⟩
  Hint "q を射影された a に置き換えます。"
  rw [← ha]
  Hint "descend の値を元の写像の値へ帰着します。"
  change H (TextII.projection s a) = f a
  Hint "写像の等号に入力 a を適用します。"
  have hv : f a = H (TextII.projection s a) := congrArg (fun k : α → β => k a) hH
  Hint "等号の向きを逆にします。"
  exact hv.symm

NewTheorem TextII.factorExist

Conclusion "商写像の全射性によって候補の値はすべて決まります。"
