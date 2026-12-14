import Game.Topics.Bijections

World "Bijections"
Level 14
Title "全射から構成した写像は右逆写像"

Introduction "inverseOfSurj f hs y は全射性 hs が保証する入力から一つを選ぶ noncomputable def です。ここでは単射性は仮定しません。"

/-- 全射から構成した写像は右逆写像。 -/
Statement {α β : Type*} (f : α → β) (hs : Function.Surjective f) (y : β) : f (TextII.inverseOfSurj f hs y) = y := by
  Hint "逆向きの写像の定義を展開し、Classical.choose (hs y) を表示します。"
  unfold TextII.inverseOfSurj
  Hint "全射性から得られた存在証明 hs y に choose_spec を適用します。"
  exact Classical.choose_spec (hs y)

NewDefinition TextII.inverseOfSurj

Conclusion "全射性だけで右逆写像を構成できました。"
