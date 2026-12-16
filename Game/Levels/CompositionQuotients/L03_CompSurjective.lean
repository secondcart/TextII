import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 3
Title "全射同士の合成"

Introduction "
合成 g ∘ f の単射性から読み取れるのは入力側の情報、全射性から読み取れるのは出力側の情報です。

終域から逆向きに証人を探します。
"

/-- 全射同士の合成。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Surjective f) (hg : Function.Surjective g) : Function.Surjective (g ∘ f) := by
  Hint (strict := true) "任意の出力 c を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro c`"
  intro c
  Hint (strict := true) "中間の元を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hg} {c} with ⟨b, hb⟩`"
  rcases hg c with ⟨b, hb⟩
  Hint (strict := true) "元の入力を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} {b} with ⟨a, ha⟩`"
  rcases hf b with ⟨a, ha⟩
  Hint (strict := true) "証人 {a} を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{a}, ?_⟩`"
  refine ⟨a, ?_⟩
  Hint (strict := true) "合成の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {g} ({f} {a}) = {c}`"
  change g (f a) = c
  Hint (strict := true) "{ha} を使って {f} {a} を {b} に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{ha}]`"
  rw [ha]
  Hint (strict := true) "仮定 {hb} で等号を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hb}`"
  exact hb

NewTheorem TextII.compInjective

Conclusion "
### 紙の証明
任意の出力 c に対し、g の全射性から g(b) = c となる b を取ります。f の全射性から f(a) = b となる a を取れば、合成は a を c に送ります。
"
