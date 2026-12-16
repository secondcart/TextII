import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 7
Title "合成が全単射の場合"

Introduction "
合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

合成の単射性から f の単射性、全射性から g の全射性を得ます。
"

/-- 合成が全単射の場合。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Bijective (g ∘ f)) : Function.Injective f ∧ Function.Surjective g := by
  Hint (strict := true) "連言を二つに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "目標は `Function.Injective {f}` です。合成の単射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.injectiveOfComp {f} {g} {h}.1`"
  exact TextII.injectiveOfComp f g h.1
  Hint (strict := true) "目標は `Function.Surjective {g}` です。合成の全射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.surjectiveOfComp {f} {g} {h}.2`"
  exact TextII.surjectiveOfComp f g h.2

NewTheorem TextII.surjectiveOfComp

Conclusion "
### 紙の証明
合成の単射性から最初の写像の単射性が、合成の全射性から最後の写像の全射性がそれぞれ従います。全単射の仮定をこの二つの性質に分けて適用します。
"
