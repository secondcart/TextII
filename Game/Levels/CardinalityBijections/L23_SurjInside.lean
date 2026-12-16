import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 23
Title "全射性の準備：g(b) が中側の場合"

Introduction "一つ前の段階から得られる a を証人とします。"

/-- 全射性の準備：g(b) が中側の場合。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) (b : β) (hb : g b ∈ TextII.sbStar f g) : ∃ a : α, TextII.sbMap f g a = b := by
  Hint "A* の元で f a = b となる証人を得ます。"
  Hint (hidden := true) "入力例：`rcases TextII.sbStepBack f g hg b hb with ⟨a, ha, heq⟩`。変数名は画面に合わせてください。"
  rcases TextII.sbStepBack f g hg b hb with ⟨a, ha, heq⟩
  Hint "この a を写像の原像として選びます。"
  Hint (hidden := true) "入力例：`refine ⟨a, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨a, ?_⟩
  Hint "中側の計算規則で f a に書き換えます。"
  Hint (hidden := true) "入力例：`rw [TextII.sbInside f g a ha]`。変数名は画面に合わせてください。"
  rw [TextII.sbInside f g a ha]
  Hint "f a = b は既に証明されています。"
  Hint (hidden := true) "入力例：`exact heq`。変数名は画面に合わせてください。"
  exact heq

NewTheorem TextII.sbStepBack

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 A* の元で f a = b となる証人を得ます。 Lean：`rcases TextII.sbStepBack f g hg b hb with ⟨a, ha, heq⟩`\n2. 現在のゴールに対応する証明操作を行う。 この a を写像の原像として選びます。 Lean：`refine ⟨a, ?_⟩`\n3. 等式または同値を用いて書き換える。 中側の計算規則で f a に書き換えます。 Lean：`rw [TextII.sbInside f g a ha]`\n4. 得られた証明を現在の結論に適用する。 f a = b は既に証明されています。 Lean：`exact heq`"
