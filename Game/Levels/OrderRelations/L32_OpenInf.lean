import Game.Topics.OrderRelations

World "OrderRelations"
Level 32
Title "開区間 (0,1) の下限は0"

Introduction "上限の証明を反転して下限を示します。"

/-- 開区間 (0,1) の下限は0。表示された命題を証明してください。 -/
Statement : TextII.InfIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 0 := by
  Hint "下界性と最大性に分けます。"
  constructor
  Hint "区間内の任意の x を取ります。"
  intro x hx
  Hint "0 < x から 0 ≤ x が従います。"
  exact le_of_lt hx.1
  Hint "任意の下界 l を取ります。"
  intro l hl
  Hint "l ≤ 0 でないと仮定します。"
  by_contra h
  Hint "l は正です。"
  have hp : 0 < l := lt_of_not_ge h
  Hint "1-l は 1 未満です。"
  have hu : 1 - l < (1 : ℝ) := sub_lt_self 1 hp
  Hint "1-l より大きい区間内の点を取ります。"
  rcases TextII.intervalWitness (1 - l) hu with ⟨x, hx, hux⟩
  Hint "点を 1-x に反転します。"
  have hy : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := TextII.reflectInterval x hx
  Hint "下界の性質を使います。"
  have hle : l ≤ 1 - x := hl _ hy
  Hint "反転した点は l より小さく矛盾です。"
  linarith

NewTheorem sub_lt_self TextII.reflectInterval

Conclusion "下限 0 も区間に属しません。"
