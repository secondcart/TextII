import Game.Topics.Bijections

World "Bijections"
Level 14
Title "全射から構成した写像は右逆写像"

Introduction "inverseOfSurj f hs y は全射性 hs が保証する入力から一つを選ぶ noncomputable def です。ここでは単射性は仮定しません。"

/-- 全射から構成した写像は右逆写像。 -/
Statement {α β : Type*} (f : α → β) (hs : Function.Surjective f) (y : β) : f (TextII.inverseOfSurj f hs y) = y := by
  Hint "逆向きの写像の定義を展開し、Classical.choose (hs y) を表示します。"
  Hint (hidden := true) "入力例：`unfold TextII.inverseOfSurj`。変数名は画面に合わせてください。"
  unfold TextII.inverseOfSurj
  Hint "全射性から得られた存在証明 hs y に choose_spec を適用します。"
  Hint (hidden := true) "入力例：`exact Classical.choose_spec (hs y)`。変数名は画面に合わせてください。"
  exact Classical.choose_spec (hs y)

NewDefinition TextII.inverseOfSurj

Conclusion "全射性だけで右逆写像を構成できました。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 逆向きの写像の定義を展開し、Classical.choose (hs y) を表示します。 Lean：`unfold TextII.inverseOfSurj`\n2. 得られた証明を現在の結論に適用する。 全射性から得られた存在証明 hs y に choose_spec を適用します。 Lean：`exact Classical.choose_spec (hs y)`"
