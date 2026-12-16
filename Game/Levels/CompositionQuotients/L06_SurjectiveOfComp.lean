import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 6
Title "命題16.1(4)：合成が全射なら最後が全射"

Introduction "合成が到達する値は最後の写像も到達する値です。"

/-- 命題16.1(4)：合成が全射なら最後が全射。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Surjective (g ∘ f)) : Function.Surjective g := by
  Hint "任意の出力 c を取ります。"
  Hint (hidden := true) "入力例：`intro c`。変数名は画面に合わせてください。"
  intro c
  Hint "合成の全射性から入力 a を取り出します。"
  Hint (hidden := true) "入力例：`rcases h c with ⟨a, ha⟩`。変数名は画面に合わせてください。"
  rcases h c with ⟨a, ha⟩
  Hint "g の定義域に属する f a を証人にします。"
  Hint (hidden := true) "入力例：`refine ⟨f a, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨f a, ?_⟩
  Hint "合成の値の等号 ha を利用します。"
  Hint (hidden := true) "入力例：`exact ha`。変数名は画面に合わせてください。"
  exact ha

NewTheorem TextII.injectiveOfComp

Conclusion "証人の型が β であることに注意しましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の出力 c を取ります。 Lean：`intro c`\n2. 仮定を分解し、必要な証人や条件を取り出す。 合成の全射性から入力 a を取り出します。 Lean：`rcases h c with ⟨a, ha⟩`\n3. 現在のゴールに対応する証明操作を行う。 g の定義域に属する f a を証人にします。 Lean：`refine ⟨f a, ?_⟩`\n4. 得られた証明を現在の結論に適用する。 合成の値の等号 ha を利用します。 Lean：`exact ha`"
