import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 3
Title "命題16.1(2)：全射同士の合成"

Introduction "終域から逆向きに証人を探します。"

/-- 命題16.1(2)：全射同士の合成。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Surjective f) (hg : Function.Surjective g) : Function.Surjective (g ∘ f) := by
  Hint "任意の出力 c を取ります。"
  Hint (hidden := true) "入力例：`intro c`。変数名は画面に合わせてください。"
  intro c
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases hg c with ⟨b, hb⟩` で中間の元を得ます。"
  rcases hg c with ⟨b, hb⟩
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases hf b with ⟨a, ha⟩` で元の入力を得ます。"
  rcases hf b with ⟨a, ha⟩
  Hint "証人 a を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨a, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨a, ?_⟩
  Hint "合成の定義を展開します。"
  Hint (hidden := true) "入力例：`change g (f a) = c`。変数名は画面に合わせてください。"
  change g (f a) = c
  Hint "ha を使って f a を b に書き換えます。"
  Hint (hidden := true) "入力例：`rw [ha]`。変数名は画面に合わせてください。"
  rw [ha]
  Hint "仮定 hb で等号を証明します。"
  Hint (hidden := true) "入力例：`exact hb`。変数名は画面に合わせてください。"
  exact hb

NewTheorem TextII.compInjective

Conclusion "二つの全射性から必要な入力を構成できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の出力 c を取ります。 Lean：`intro c`\n2. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases hg c with ⟨b, hb⟩`\n3. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases hf b with ⟨a, ha⟩`\n4. 現在のゴールに対応する証明操作を行う。 証人 a を選びます。 Lean：`refine ⟨a, ?_⟩`\n5. 定義上等しい具体的な式に読み替える。 合成の定義を展開します。 Lean：`change g (f a) = c`\n6. 等式または同値を用いて書き換える。 ha を使って f a を b に書き換えます。 Lean：`rw [ha]`\n7. 得られた証明を現在の結論に適用する。 仮定 hb で等号を証明します。 Lean：`exact hb`"
