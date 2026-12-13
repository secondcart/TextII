import Game.Topics.OrderRelations

World "OrderRelations"
Level 30
Title "開区間 (0,1) の上限は1"

Introduction "上限 1 は区間に属しません。上界の最小性を反例で確認します。"

/-- 開区間 (0,1) の上限は1。表示された命題を証明してください。 -/
Statement : TextII.SupIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 1 := by
  Hint "上界性と最小性に分けます。"
  constructor
  Hint "区間内の任意の x を取ります。"
  intro x hx
  Hint "x < 1 から x ≤ 1 が従います。"
  exact le_of_lt hx.2
  Hint "任意の上界 u を取ります。"
  intro u hu
  Hint "1 ≤ u でないと仮定します。"
  by_contra h
  Hint "u は 1 より小さくなります。"
  have hu1 : u < 1 := lt_of_not_ge h
  Hint "区間内に u より大きな点を構成します。"
  rcases TextII.intervalWitness u hu1 with ⟨x, hx, hux⟩
  Hint "u が上界なら x は u 以下です。"
  have hle : x ≤ u := hu x hx
  Hint "二つの不等式は矛盾します。"
  linarith

NewTheorem lt_of_not_ge TextII.intervalWitness

Conclusion "上限は集合に属する必要がないことが分かります。"
