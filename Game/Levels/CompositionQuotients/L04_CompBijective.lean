import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 4
Title "全単射同士の合成"

Introduction "
合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

既に証明した二つの命題を組み合わせます。
"

/-- 全単射同士の合成。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Bijective f) (hg : Function.Bijective g) : Function.Bijective (g ∘ f) := by
  Hint (strict := true) "単射性と全射性を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "両方の単射性を前の定理に渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.compInjective {f} {g} {hf}.1 {hg}.1`"
  exact TextII.compInjective f g hf.1 hg.1
  Hint (strict := true) "両方の全射性を前の定理に渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.compSurjective {f} {g} {hf}.2 {hg}.2`"
  exact TextII.compSurjective f g hf.2 hg.2

NewTheorem TextII.compSurjective

Conclusion "
### 証明を振り返る
一つ目と二つ目の写像がともに単射なら合成も入力を区別できます。ともに全射なら原像を逆順にたどれるので、合成は全単射です。
"
