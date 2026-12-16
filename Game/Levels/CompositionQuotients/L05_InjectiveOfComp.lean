import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 5
Title "合成が単射なら最初が単射"

Introduction "
合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

最初の写像で区別を失うと、合成で区別を取り戻せません。
"

/-- 合成が単射なら最初が単射。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  Hint (strict := true) "任意の入力 a, b と {f} a = {f} b を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "等号の両辺に {g} を作用させて合成の値の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hcomp : ({g} ∘ {f}) {a} = ({g} ∘ {f}) {b} := congrArg {g} {hab}`"
  have hcomp : (g ∘ f) a = (g ∘ f) b := congrArg g hab
  Hint (strict := true) "合成の単射性を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h}`"
  apply h
  Hint (strict := true) "目標は `({g} ∘ {f}) {a} = ({g} ∘ {f}) {b}` です。合成の等号を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hcomp}`"
  exact hcomp

NewTheorem TextII.compBijective

Conclusion "
### 紙の証明
f(a) = f(b) なら g を両辺に作用させて g(f(a)) = g(f(b)) です。仮定した合成の単射性を適用して a = b を得ます。g 自身の単射性は必要ありません。
"
