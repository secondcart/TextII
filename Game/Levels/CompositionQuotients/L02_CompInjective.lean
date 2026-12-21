import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 2
Title "単射同士の合成"

Introduction "
二つの単射を続けて使います。合成の出力が等しいとき、どちらの単射性を先に使えば、中間の値が等しいと分かるでしょうか。
"

/-- 単射同士の合成。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  Hint "任意の入力 a, b と合成の値の等号を導入します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "外側の写像 {g} の単射性から、どの二つの中間の値が一致しますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hmid : {f} {a} = {f} {b} := {hg} {hab}`"
  have hmid : f a = f b := hg hab
  Hint "入力の等号を得るには、今度は {f} の単射性を使います。"
  Hint (hidden := true) "入力例　`apply {hf}`"
  apply hf
  Hint "得られた中間の等号を利用します。"
  Hint (hidden := true) "入力例　`exact {hmid}`"
  exact hmid

Conclusion "
### 紙の証明
g(f(a)) = g(f(b)) とします。g の単射性を使うと f(a) = f(b) です。次に f の単射性を使えば a = b を得ます。外側から順に入力を復元しました。
"
