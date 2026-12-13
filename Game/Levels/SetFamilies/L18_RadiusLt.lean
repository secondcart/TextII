import Game.Topics.SetFamilies

World "SetFamilies"
Level 18
Title "任意の正の実数より小さい 1/n を選ぶ"

Introduction "1/r より大きい正の自然数 n を選びます。正の分母を払うと 1 < n*r になり、これを 1/n < r に戻します。分母の正性を忘れないでください。"

/-- 任意の正の実数より小さい 1/n を選ぶ。表示された命題を証明してください。 -/
Statement (r : ℝ) (hr : 0 < r) : ∃ n : TextII.PositiveIndex, TextII.radius n < r := by
  Hint "`rcases TextII.existsPositiveIndexGt (1 / r) with ⟨n, hn⟩` で添字を選びます。"
  rcases TextII.existsPositiveIndexGt (1 / r) with ⟨n, hn⟩
  Hint "`have hnpos : 0 < (n.val : ℝ) := TextII.indexCastPos n` で分母の正性を得ます。"
  have hnpos : 0 < (n.val : ℝ) := TextII.indexCastPos n
  Hint "`have hmul : 1 < (n.val : ℝ) * r := (div_lt_iff₀ hr).mp hn` で正の r を払います。"
  have hmul : 1 < (n.val : ℝ) * r := (div_lt_iff₀ hr).mp hn
  Hint "`refine ⟨n, ?_⟩` で証人を指定します。"
  refine ⟨n, ?_⟩
  Hint "`change 1 / (n.val : ℝ) < r` で半径の定義を展開します。"
  change 1 / (n.val : ℝ) < r
  Hint "`apply (div_lt_iff₀ hnpos).mpr` で分母を払った目標に変えます。"
  apply (div_lt_iff₀ hnpos).mpr
  Hint "`rw [mul_comm r (n.val : ℝ)]` で積の順序を仮定に合わせます。"
  rw [mul_comm r (n.val : ℝ)]
  Hint "`exact {hmul}` で不等式を示します。"
  exact hmul

NewTheorem div_lt_iff₀ mul_comm TextII.radiusPos

Conclusion "正の実数のどんな小さな幅に対しても、それより小さい 1/n を選べます。"
