import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 7
Title "合成が全単射の場合"

Introduction "
第5・6問を一緒に使います。合成が全単射だと分かれば、最初と最後の写像についてそれぞれ何を結論できますか。
"

/-- 合成が全単射の場合。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Bijective (g ∘ f)) : Function.Injective f ∧ Function.Surjective g := by
  Hint "連言を二つに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "目標は `Function.Injective {f}` です。合成の単射性を利用します。"
  Hint (hidden := true) "入力例　`exact TextII.injectiveOfComp {f} {g} {h}.1`"
  exact TextII.injectiveOfComp f g h.1
  Hint "目標は `Function.Surjective {g}` です。合成の全射性を利用します。"
  Hint (hidden := true) "入力例　`exact TextII.surjectiveOfComp {f} {g} {h}.2`"
  exact TextII.surjectiveOfComp f g h.2

NewTheorem TextII.surjectiveOfComp

Conclusion "
### 紙の証明
合成の単射性から最初の写像の単射性が、合成の全射性から最後の写像の全射性がそれぞれ従います。全単射の仮定をこの二つの性質に分けて適用します。
"
