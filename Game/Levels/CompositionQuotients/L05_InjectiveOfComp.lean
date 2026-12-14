import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 5
Title "命題16.1(3)：合成が単射なら最初が単射"

Introduction "最初の写像で区別を失うと、合成で区別を取り戻せません。"

/-- 命題16.1(3)：合成が単射なら最初が単射。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  Hint "任意の入力 a, b と f a = f b を導入します。"
  intro a b hab
  Hint "等号の両辺に g を作用させて合成の値の等号を得ます。"
  have hcomp : (g ∘ f) a = (g ∘ f) b := congrArg g hab
  Hint "合成の単射性を適用します。"
  apply h
  Hint "合成の等号を使います。"
  exact hcomp

NewTheorem TextII.compBijective

Conclusion "g の単射性は仮定していません。"
