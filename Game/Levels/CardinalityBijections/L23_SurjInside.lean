import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 23
Title "全射性：g(b) が内側の場合"

Introduction "
第22問で見つけた f の原像を、構成中の写像の原像にも使えますか。その元がどこに属していたかが鍵です。
"

/-- 全射性：g(b) が内側の場合。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  Hint (strict := true) "A* の元で {f} a = {b} となる証人を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.sbStepBack {f} {g} {hg} {b} {hb} with ⟨a, ha, heq⟩`"
  rcases TextII.sbStepBack f g hg b hb with ⟨a, ha, heq⟩
  Hint "この {a} を写像の原像として選びます。"
  Hint (hidden := true) "入力例　`refine ⟨{a}, ?_⟩`"
  refine ⟨a, ?_⟩
  Hint "内側の計算規則で {f} {a} に書き換えます。"
  Hint (hidden := true) "入力例　`rw [TextII.sbInside {f} {g} {a} {ha}]`"
  rw [TextII.sbInside f g a ha]
  Hint "{f} {a} = {b} は既に証明されています。"
  Hint (hidden := true) "入力例　`exact {heq}`"
  exact heq

NewTheorem TextII.sbStepBack

Conclusion "
### 証明を振り返る
`g b` が内側なら、内側の元 a で `f a = b` となるものが存在します。第15問によってこの a での値は `f a` ですから、確かに b に届きます。
"
