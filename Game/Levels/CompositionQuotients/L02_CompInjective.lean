import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 2
Title "命題16.1(1)：単射同士の合成"

Introduction "出力の等号から g の単射性、次に f の単射性を利用します。"

/-- 命題16.1(1)：単射同士の合成。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  Hint "任意の入力 a, b と合成の値の等号を導入します。"
  intro a b hab
  Hint "合成の値を展開します。"
  change g (f a) = g (f b) at hab
  Hint "`have hmid : f a = f b := hg hab` で中間の値の等号を得ます。"
  have hmid : f a = f b := hg hab
  Hint "`apply hf` で入力の等号を中間の値の等号に帰着します。"
  apply hf
  Hint "得られた中間の等号を利用します。"
  exact hmid


Conclusion "単射性を利用する順序は写像の適用順序と逆です。"
