import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 2
Title "単射同士の合成"

Introduction "
合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

出力の等号から g の単射性、次に f の単射性を利用します。
"

/-- 単射同士の合成。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  Hint (strict := true) "任意の入力 a, b と合成の値の等号を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "中間の値の等号を得ます。途中で使う `{f} {a} = {f} {b}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hmid : {f} {a} = {f} {b} := {hg} {hab}`"
  have hmid : f a = f b := hg hab
  Hint (strict := true) "入力の等号を中間の値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hf}`"
  apply hf
  Hint (strict := true) "得られた中間の等号を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hmid}`"
  exact hmid

Conclusion "
### 紙の証明
g(f(a)) = g(f(b)) とします。g の単射性を使うと f(a) = f(b) です。次に f の単射性を使えば a = b を得ます。外側から順に入力を復元しました。
"
