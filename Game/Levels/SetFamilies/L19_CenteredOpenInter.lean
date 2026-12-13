import Game.Topics.SetFamilies

World "SetFamilies"
Level 19
Title "例8.1前半：原点を中心とする開区間の共通部分"

Introduction "A_n = (-1/n,1/n) の無限個の共通部分は {0} です。x ≠ 0 なら |x| より小さい半径を選べることを使います。逆方向ではすべての半径が正であることを使います。"

/-- 例8.1前半：原点を中心とする開区間の共通部分。表示された命題を証明してください。 -/
Statement : (⋂ n, TextII.centeredOpen n) = ({0} : Set ℝ) := by
  Hint "`ext x` で所属条件を比較します。"
  ext x
  Hint "`rw [Set.mem_iInter, Set.mem_singleton_iff]` で全称量化と等号に変えます。"
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  Hint "`constructor` で両方向を証明します。"
  constructor
  Hint "`intro hall` で全区間への所属を仮定します。"
  intro hall
  Hint "`by_contra hne` で x ≠ 0 と仮定します。"
  by_contra hne
  Hint "`have hp : 0 < |x| := abs_pos.mpr hne` で絶対値の正性を得ます。"
  have hp : 0 < |x| := abs_pos.mpr hne
  Hint "`rcases TextII.existsRadiusLt |x| hp with ⟨n, hn⟩` で半径が |x| より小さい添字を選びます。"
  rcases TextII.existsRadiusLt |x| hp with ⟨n, hn⟩
  Hint "`have hx := hall n` でその区間への所属を得ます。"
  have hx := hall n
  Hint "`change -TextII.radius n < x ∧ x < TextII.radius n at hx` で開区間の条件を展開します。"
  change -TextII.radius n < x ∧ x < TextII.radius n at hx
  Hint "`have habs : |x| < TextII.radius n := abs_lt.mpr hx` で絶対値の不等式にします。"
  have habs : |x| < TextII.radius n := abs_lt.mpr hx
  Hint "`linarith` で二つの逆向きの厳密不等式に矛盾します。"
  linarith
  Hint "逆方向です。`intro hx`。"
  intro hx
  Hint "`subst x` で x を 0 に置き換えます。"
  subst x
  Hint "`intro n` で任意の正の添字を取ります。"
  intro n
  Hint "`change -TextII.radius n < 0 ∧ 0 < TextII.radius n` で区間の条件を展開します。"
  change -TextII.radius n < 0 ∧ 0 < TextII.radius n
  Hint "`have hp := TextII.radiusPos n` で半径の正性を得ます。"
  have hp := TextII.radiusPos n
  Hint "`constructor` で二つの不等式に分けます。"
  constructor
  Hint "`linarith` で負の半径が0より小さいことを示します。"
  linarith
  Hint "`exact {hp}` で半径の正性を示します。"
  exact hp

NewDefinition TextII.centeredOpen
NewTheorem abs_pos abs_lt TextII.existsRadiusLt

Conclusion "有限個の共通部分が開区間でも、無限個の共通部分は一点集合になることがあります。"
