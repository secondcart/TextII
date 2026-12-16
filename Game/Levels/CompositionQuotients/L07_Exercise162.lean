import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 7
Title "演習16.2：合成が全単射の場合"

Introduction "合成の単射性から f の単射性、全射性から g の全射性を得ます。"

/-- 演習16.2：合成が全単射の場合。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Bijective (g ∘ f)) : Function.Injective f ∧ Function.Surjective g := by
  Hint "連言を二つに分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "合成の単射性を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.injectiveOfComp f g h.1`。変数名は画面に合わせてください。"
  exact TextII.injectiveOfComp f g h.1
  Hint "合成の全射性を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.surjectiveOfComp f g h.2`。変数名は画面に合わせてください。"
  exact TextII.surjectiveOfComp f g h.2

NewTheorem TextII.surjectiveOfComp

Conclusion "f の全射性と g の単射性までは保証されません。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 連言を二つに分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 合成の単射性を利用します。 Lean：`exact TextII.injectiveOfComp f g h.1`\n3. 得られた証明を現在の結論に適用する。 合成の全射性を利用します。 Lean：`exact TextII.surjectiveOfComp f g h.2`"
