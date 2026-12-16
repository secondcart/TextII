import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 5
Title "命題16.1(3)：合成が単射なら最初が単射"

Introduction "最初の写像で区別を失うと、合成で区別を取り戻せません。"

/-- 命題16.1(3)：合成が単射なら最初が単射。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  Hint "任意の入力 a, b と f a = f b を導入します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint (strict := true) "等号の両辺に g を作用させて合成の値の等号を得ます。"
  Hint (hidden := true) "入力例：`have hcomp : (g ∘ f) a = (g ∘ f) b := congrArg g hab`。変数名は画面に合わせてください。"
  have hcomp : (g ∘ f) a = (g ∘ f) b := congrArg g hab
  Hint "合成の単射性を適用します。"
  Hint (hidden := true) "入力例：`apply h`。変数名は画面に合わせてください。"
  apply h
  Hint "合成の等号を使います。"
  Hint (hidden := true) "入力例：`exact hcomp`。変数名は画面に合わせてください。"
  exact hcomp

NewTheorem TextII.compBijective

Conclusion "g の単射性は仮定していません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の入力 a, b と f a = f b を導入します。 Lean：`intro a b hab`\n2. 後で利用する中間結果を証明する。 等号の両辺に g を作用させて合成の値の等号を得ます。 Lean：`have hcomp : (g ∘ f) a = (g ∘ f) b := congrArg g hab`\n3. 結論を導く定理の前提を新たな目標とする。 合成の単射性を適用します。 Lean：`apply h`\n4. 得られた証明を現在の結論に適用する。 合成の等号を使います。 Lean：`exact hcomp`"
