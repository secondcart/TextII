import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 23
Title "全射性の準備：g(b) が中側の場合"

Introduction "
出力 b を固定して g b の場所で場合分けします。星印の集合に入るなら、出発点にはなれないので一段階戻れます。

一つ前の段階から得られる a を証人とします。
"

/-- 全射性の準備：g(b) が中側の場合。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  Hint (strict := true) "A* の元で {f} a = {b} となる証人を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.sbStepBack {f} {g} {hg} {b} {hb} with ⟨a, ha, heq⟩`"
  rcases TextII.sbStepBack f g hg b hb with ⟨a, ha, heq⟩
  Hint (strict := true) "この {a} を写像の原像として選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{a}, ?_⟩`"
  refine ⟨a, ?_⟩
  Hint (strict := true) "中側の計算規則で {f} {a} に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.sbInside {f} {g} {a} {ha}]`"
  rw [TextII.sbInside f g a ha]
  Hint (strict := true) "{f} {a} = {b} は既に証明されています。"
  Hint (hidden := true) (strict := true) "入力例　`exact {heq}`"
  exact heq

NewTheorem TextII.sbStepBack

Conclusion "
### 証明を振り返る
g b が内側なら、内側のある a に対して g (f a) = g b です。g の単射性で f a = b となり、内側の枝から b に届きます。
"
