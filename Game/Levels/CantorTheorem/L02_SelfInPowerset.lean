import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 2
Title "集合は自身の冪集合に属する"

Introduction "集合は自身の冪集合に属する。定義と仮定の意味を確認しながら証明しましょう。"

/-- 集合は自身の冪集合に属する。 -/
Statement {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  Hint "冪集合への所属を部分集合の条件に変えます。"
  Hint (hidden := true) "入力例：`change A ⊆ A`。変数名は画面に合わせてください。"
  change A ⊆ A
  Hint "任意の元 x と所属の証明 hx を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "同じ所属条件がゴールなので hx を使います。"
  Hint (hidden := true) "入力例：`exact hx`。変数名は画面に合わせてください。"
  exact hx


Conclusion "集合は自身の冪集合に属するを確認しました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 冪集合への所属を部分集合の条件に変えます。 Lean：`change A ⊆ A`\n2. 仮定を置くか、任意の対象を固定する。 任意の元 x と所属の証明 hx を取ります。 Lean：`intro x hx`\n3. 得られた証明を現在の結論に適用する。 同じ所属条件がゴールなので hx を使います。 Lean：`exact hx`"
