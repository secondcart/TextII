import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 6
Title "命題16.1(4)：合成が全射なら最後が全射"

Introduction "合成が到達する値は最後の写像も到達する値です。"

/-- 命題16.1(4)：合成が全射なら最後が全射。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Surjective (g ∘ f)) : Function.Surjective g := by
  Hint "任意の出力 c を取ります。"
  intro c
  Hint "合成の全射性から入力 a を取り出します。"
  rcases h c with ⟨a, ha⟩
  Hint "g の定義域に属する f a を証人にします。"
  refine ⟨f a, ?_⟩
  Hint "合成の値の等号 ha を利用します。"
  exact ha

NewTheorem TextII.injectiveOfComp

Conclusion "証人の型が β であることに注意しましょう。"
