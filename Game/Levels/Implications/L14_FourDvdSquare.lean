import Game.Topics.Implications

World "Implications"
Level 14
Title "演習3.7(1)①：十分条件の証明"

Introduction "
n が4の倍数であることは、n² が4の倍数となるための十分条件でしょうか。十分性を示すため、条件を仮定して結論を導きます。
"

/-- 演習3.7(1)①：十分条件の証明。表示された命題を証明してください。 -/
Statement (n : ℤ) : 4 ∣ n → 4 ∣ n ^ 2 := by
  Hint "`intro h` で4 ∣ n を仮定します。"
  intro h
  Hint "`rcases {h} with ⟨k, hk⟩` で n = 4*k を得ます。"
  rcases h with ⟨k, hk⟩
  Hint "`use 4 * {k} ^ 2` で証人を選びます。"
  use 4 * k ^ 2
  Hint "`rw [{hk}]` で n を置き換えます。"
  rw [hk]
  Hint "`ring` で等式を証明します。"
  ring

Conclusion "
n = 4k なら n² = 4(4k²) です。十分条件は矢印の出発点です。必要性は次の問題で検討します。
"
