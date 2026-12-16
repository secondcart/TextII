import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 15
Title "空集合の部分集合は空集合だけ"

Introduction "空集合と、空集合をただ一つの元として含む集合は異なります。Set Empty の元がすべて空集合と一致することを示します。"

/-- 空集合の部分集合は空集合だけ。 -/
Statement (S : Set Empty) : S = ∅ := by
  Hint "集合の等号を元ごとの所属条件に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の元 x を取ると、その型は Empty です。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "Empty にはコンストラクタがないため、場合分けですべての目標が消えます。"
  Hint (hidden := true) "入力例：`cases x`。変数名は画面に合わせてください。"
  cases x

NewTheorem TextII.cantorEmptyPowerUnique

Conclusion "空集合の部分集合は空集合だけを確認しました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の等号を元ごとの所属条件に帰着します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の元 x を取ると、その型は Empty です。 Lean：`intro x`\n3. 現在のゴールに対応する証明操作を行う。 Empty にはコンストラクタがないため、場合分けですべての目標が消えます。 Lean：`cases x`"
