import Game.Topics.Sets

World "Sets"
Level 13
Title "空集合は任意の集合の部分集合"

Introduction "
空集合には元がないので、包含の反例は存在しません。定義から証明します。
"

/-- 空集合は任意の集合の部分集合。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Set α) : (∅ : Set α) ⊆ A := by
  Hint "`intro x hx` で任意の対象が空集合に属すると仮定します。"
  intro x hx
  Hint "`change False at {hx}` で空集合への所属の意味を明示します。"
  change False at hx
  Hint "矛盾から任意の命題を導けます。`exact False.elim {hx}`。"
  exact False.elim hx

NewTheorem False.elim

Conclusion "
空集合の元を作ったわけではありません。所属を仮定すると矛盾するため、含意が成立します。
"
