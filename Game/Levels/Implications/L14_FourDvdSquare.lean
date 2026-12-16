import Game.Topics.Implications

World "Implications"
Level 14
Title "演習3.7(1)①：十分条件の証明"

Introduction "
n が4の倍数であることは、n² が4の倍数となるための十分条件でしょうか。十分性を示すため、条件を仮定して結論を導きます。
"

/-- 演習3.7(1)①：十分条件の証明。表示された命題を証明してください。 -/
Statement (n : ℤ) : 4 ∣ n → 4 ∣ n ^ 2 := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で4 ∣ n を仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨k, hk⟩` で n = 4*k を得ます。"
  rcases h with ⟨k, hk⟩
  Hint "存在を示すための具体的な証人を選ぶ。"
  Hint (hidden := true) "`use 4 * {k} ^ 2` で証人を選びます。"
  use 4 * k ^ 2
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [{hk}]` で n を置き換えます。"
  rw [hk]
  Hint "環の演算規則で多項式の等式を確認する。"
  Hint (hidden := true) "`ring` で等式を証明します。"
  ring

Conclusion "
n = 4k なら n² = 4(4k²) です。十分条件は矢印の出発点です。必要性は次の問題で検討します。
"
