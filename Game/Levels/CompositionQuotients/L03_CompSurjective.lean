import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 3
Title "全射同士の合成"

Introduction "
第2問では等号を入力へさかのぼりました。今度は終点 c を決めて、そこに届く出発点を探します。中間の元はどちらの全射性から得られますか。
"

/-- 全射同士の合成。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Surjective f) (hg : Function.Surjective g) : Function.Surjective (g ∘ f) := by
  Hint "任意の出力 c を取ります。"
  Hint (hidden := true) "入力例　`intro c`"
  intro c
  Hint (strict := true) "最後の写像 {g} で {c} に届く中間の元を探します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hg} {c} with ⟨b, hb⟩`"
  rcases hg c with ⟨b, hb⟩
  Hint (strict := true) "その中間の元 {b} まで {f} でたどり着けるのはなぜですか。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} {b} with ⟨a, ha⟩`"
  rcases hf b with ⟨a, ha⟩
  Hint "得られた二つの元のうち、合成の定義域に属するのはどちらですか。"
  Hint (hidden := true) "入力例　`refine ⟨{a}, ?_⟩`"
  refine ⟨a, ?_⟩
  Hint "内側の写像、外側の写像の順に値を計算する形に直します。"
  Hint (hidden := true) "入力例　`change {g} ({f} {a}) = {c}`"
  change g (f a) = c
  Hint "{ha} を使って {f} {a} を {b} に書き換えます。"
  Hint (hidden := true) "入力例　`rw [{ha}]`"
  rw [ha]
  Hint "仮定 {hb} で等号を証明します。"
  Hint (hidden := true) "入力例　`exact {hb}`"
  exact hb

NewTheorem TextII.compInjective

Conclusion "
### 紙の証明
任意の出力 c に対し、g の全射性から g(b) = c となる b を取ります。f の全射性から f(a) = b となる a を取れば、合成は a を c に送ります。
"
