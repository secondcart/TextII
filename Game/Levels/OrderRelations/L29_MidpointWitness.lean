import Game.Topics.OrderRelations

World "OrderRelations"
Level 29
Title "開区間：上界候補より大きい点を作る"

Introduction "u が負の場合もあるので max u 0 を使います。中点を選ぶ数学的な理由を考えます。"

/-- 開区間：上界候補より大きい点を作る。表示された命題を証明してください。 -/
Statement (u : ℝ) (hu : u < 1) : ∃ x ∈ Set.Ioo (0 : ℝ) 1, u < x := by
  Hint "0 と u の大きい方は非負です。"
  have h0 : (0 : ℝ) ≤ max u 0 := le_max_right u 0
  Hint "その値は u 以上です。"
  have h1 : u ≤ max u 0 := le_max_left u 0
  Hint "0 は 1 より小さいという既存定理を使います。"
  have hz : (0 : ℝ) < 1 := zero_lt_one
  Hint "u も 0 も 1 未満なので最大値も 1 未満です。"
  have ht : max u 0 < 1 := max_lt_iff.mpr ⟨hu, hz⟩
  Hint "最大値と 1 の中点を証人に選びます。"
  refine ⟨(max u 0 + 1) / 2, ?_, ?_⟩
  Hint "開区間への所属を二つの不等式に分けます。"
  constructor
  Hint "中点が正であることを示します。"
  linarith
  Hint "中点が 1 より小さいことを示します。"
  linarith
  Hint "中点は u より大きいことを示します。"
  linarith

NewTheorem le_max_right le_max_left max_lt_iff zero_lt_one TextII.singletonInf

Conclusion "この点は u が上界でないことの反例になります。"
