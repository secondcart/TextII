import Game.Topics.SetFamilies

World "SetFamilies"
Level 25
Title "演習8.3(1)：閉区間の和集合は実数全体"

Introduction "A_n = [-n,n] の和集合は実数全体です。任意の実数 x を取り、Archimedes性で |x| より大きい正の添字を選びます。"

/-- 演習8.3(1)：閉区間の和集合は実数全体。表示された命題を証明してください。 -/
Statement : (⋃ n, TextII.closedFamily n) = (Set.univ : Set ℝ) := by
  Hint "`ext x` で所属条件を比較します。"
  ext x
  Hint "`rw [Set.mem_iUnion]` で和集合を存在量化にします。"
  rw [Set.mem_iUnion]
  Hint "`change (∃ n, x ∈ TextII.closedFamily n) ↔ True` で全体集合を展開します。"
  change (∃ n, x ∈ TextII.closedFamily n) ↔ True
  Hint "`constructor` で二方向に分けます。"
  constructor
  Hint "`intro h` で和集合への所属を仮定します。"
  intro h
  Hint "`exact True.intro` で実数全体への所属を示します。"
  exact True.intro
  Hint "逆方向です。`intro h`。"
  intro h
  Hint "`rcases TextII.existsPositiveIndexGt |x| with ⟨n, hn⟩` で |x| より大きい添字を選びます。"
  rcases TextII.existsPositiveIndexGt |x| with ⟨n, hn⟩
  Hint "`refine ⟨n, ?_⟩` で証人を指定します。"
  refine ⟨n, ?_⟩
  Hint "`change -(n.val : ℝ) ≤ x ∧ x ≤ (n.val : ℝ)` で閉区間を展開します。"
  change -(n.val : ℝ) ≤ x ∧ x ≤ (n.val : ℝ)
  Hint "`have hb := abs_lt.mp hn` で両側の厳密不等式を取り出します。"
  have hb := abs_lt.mp hn
  Hint "`constructor` で二つの広義不等式に分けます。"
  constructor
  Hint "`exact le_of_lt {hb}.1` で左端の条件を示します。"
  exact le_of_lt hb.1
  Hint "`exact le_of_lt {hb}.2` で右端の条件を示します。"
  exact le_of_lt hb.2

NewDefinition Set.Icc TextII.closedFamily
NewTheorem TextII.relativeComplInter

Conclusion "Archimedes性で選んだ添字は、x が和集合に属することの証人です。"
