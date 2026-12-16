import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 18
Title "共通部分は左側の集合の部分集合"

Introduction "共通部分は左側の集合の部分集合。仮定と証明目標を確認しましょう。"

/-- 共通部分は左側の集合の部分集合。 -/
Statement {U : Type*} (I K : Set U) : I ∩ K ⊆ I := by
  Hint "共通部分の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "共通部分の所属条件の第一成分を使います。"
  Hint (hidden := true) "入力例：`exact hx.1`。変数名は画面に合わせてください。"
  exact hx.1

NewTheorem TextII.interInductive

Conclusion "共通部分は左側の集合の部分集合を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 共通部分の元を取ります。 Lean：`intro x hx`\n2. 得られた証明を現在の結論に適用する。 共通部分の所属条件の第一成分を使います。 Lean：`exact hx.1`"
