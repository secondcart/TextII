import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 26
Title "演習11.8-A：法4の同値類の具体的な形"

Introduction "class4 r は法4の合同関係での r の同値類です。x-r=4*k と x=4*k+r の同値を示します。"

/-- 演習11.8-A：法4の同値類の具体的な形。表示された命題を証明してください。 -/
Statement (r : ℤ) : TextII.class4 r = {x : ℤ | ∃ k : ℤ, x = 4 * k + r} := by
  Hint "集合の外延性を使います。"
  apply Set.ext
  Hint "任意の整数 x を取ります。"
  intro x
  Hint "両方の集合への所属条件を存在命題へ展開します。"
  change (∃ k : ℤ, x - r = 4 * k) ↔ (∃ k : ℤ, x = 4 * k + r)
  Hint "二方向に分けます。"
  constructor
  Hint "左辺を仮定します。"
  intro h
  Hint "整数 k と等式を取り出します。"
  rcases h with ⟨k, hk⟩
  Hint "同じ k を証人に選びます。"
  refine ⟨k, ?_⟩
  Hint "整数の等式を変形します。"
  omega
  Hint "逆方向を仮定します。"
  intro h
  Hint "整数 k と等式を取り出します。"
  rcases h with ⟨k, hk⟩
  Hint "同じ k を証人に選びます。"
  refine ⟨k, ?_⟩
  Hint "x-r=4*k を導きます。"
  omega

NewDefinition TextII.class4

Conclusion "各同値類を整数の一次式で表せました。"
