import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 14
Title "A* の外では g の原像が存在する"

Introduction "A₀ は A* の一部です。g の像に属さないと仮定すると A₀ に属するので矛盾します。"

/-- A* の外では g の原像が存在する。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : ∃ b : β, g b = a := by
  Hint "命題について古典論理を利用します。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint "g の原像が存在しないと仮定します。"
  Hint (hidden := true) "入力例：`by_contra hr`。変数名は画面に合わせてください。"
  by_contra hr
  Hint "a が A* に属することを示せば矛盾します。"
  Hint (hidden := true) "入力例：`apply ha`。変数名は画面に合わせてください。"
  apply ha
  Hint "所属する段階を示します。"
  Hint (hidden := true) "入力例：`apply (TextII.sbStarMem f g a).mpr`。変数名は画面に合わせてください。"
  apply (TextII.sbStarMem f g a).mpr
  Hint "出発点の段階0を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨0, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨0, ?_⟩
  Hint "原像がないことは A₀ への所属と定義上同じです。"
  Hint (hidden := true) "入力例：`exact hr`。変数名は画面に合わせてください。"
  exact hr

NewTheorem TextII.sbStarClosed

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 命題について古典論理を利用します。 Lean：`classical`\n2. 結論の否定を仮定して矛盾を導く。 g の原像が存在しないと仮定します。 Lean：`by_contra hr`\n3. 結論を導く定理の前提を新たな目標とする。 a が A* に属することを示せば矛盾します。 Lean：`apply ha`\n4. 結論を導く定理の前提を新たな目標とする。 所属する段階を示します。 Lean：`apply (TextII.sbStarMem f g a).mpr`\n5. 現在のゴールに対応する証明操作を行う。 出発点の段階0を選びます。 Lean：`refine ⟨0, ?_⟩`\n6. 得られた証明を現在の結論に適用する。 原像がないことは A₀ への所属と定義上同じです。 Lean：`exact hr`"
