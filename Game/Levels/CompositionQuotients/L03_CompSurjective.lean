import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 3
Title "命題16.1(2)：全射同士の合成"

Introduction "終域から逆向きに証人を探します。"

/-- 命題16.1(2)：全射同士の合成。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Surjective f) (hg : Function.Surjective g) : Function.Surjective (g ∘ f) := by
  Hint "任意の出力 c を取ります。"
  intro c
  Hint "`rcases hg c with ⟨b, hb⟩` で中間の元を得ます。"
  rcases hg c with ⟨b, hb⟩
  Hint "`rcases hf b with ⟨a, ha⟩` で元の入力を得ます。"
  rcases hf b with ⟨a, ha⟩
  Hint "証人 a を選びます。"
  refine ⟨a, ?_⟩
  Hint "合成の定義を展開します。"
  change g (f a) = c
  Hint "ha を使って f a を b に書き換えます。"
  rw [ha]
  Hint "仮定 hb で等号を証明します。"
  exact hb

NewTheorem TextII.compInjective

Conclusion "二つの全射性から必要な入力を構成できました。"
