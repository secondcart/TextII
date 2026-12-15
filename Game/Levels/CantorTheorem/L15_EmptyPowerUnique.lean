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
  apply Set.ext
  Hint "任意の元 x を取ると、その型は Empty です。"
  intro x
  Hint "Empty にはコンストラクタがないため、場合分けですべての目標が消えます。"
  cases x

NewTheorem TextII.cantorEmptyPowerUnique

Conclusion "空集合の部分集合は空集合だけを確認しました。"
