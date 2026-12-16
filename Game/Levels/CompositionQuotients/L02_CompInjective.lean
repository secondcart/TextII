import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 2
Title "命題16.1(1)：単射同士の合成"

Introduction "出力の等号から g の単射性、次に f の単射性を利用します。"

/-- 命題16.1(1)：単射同士の合成。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  Hint "任意の入力 a, b と合成の値の等号を導入します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "合成の値を展開します。"
  Hint (hidden := true) "入力例：`change g (f a) = g (f b) at hab`。変数名は画面に合わせてください。"
  change g (f a) = g (f b) at hab
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have hmid : f a = f b := hg hab` で中間の値の等号を得ます。"
  have hmid : f a = f b := hg hab
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply hf` で入力の等号を中間の値の等号に帰着します。"
  apply hf
  Hint "得られた中間の等号を利用します。"
  Hint (hidden := true) "入力例：`exact hmid`。変数名は画面に合わせてください。"
  exact hmid


Conclusion "単射性を利用する順序は写像の適用順序と逆です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の入力 a, b と合成の値の等号を導入します。 Lean：`intro a b hab`\n2. 定義上等しい具体的な式に読み替える。 合成の値を展開します。 Lean：`change g (f a) = g (f b) at hab`\n3. 後で利用する中間結果を証明する。 Lean：`have hmid : f a = f b := hg hab`\n4. 結論を導く定理の前提を新たな目標とする。 Lean：`apply hf`\n5. 得られた証明を現在の結論に適用する。 得られた中間の等号を利用します。 Lean：`exact hmid`"
