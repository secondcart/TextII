import Game.Topics.Implications

World "Implications"
Level 16
Title "演習3.7(2)：必要十分条件"

Introduction "
今度は n が偶数であることが n² が4の倍数であるための必要十分条件となることを示します。順方向は具体的な証人、逆方向は二つの証明済みの定理を組み合わせます。
"

/-- 演習3.7(2)：必要十分条件。表示された命題を証明してください。 -/
Statement (n : ℤ) : Even n ↔ 4 ∣ n ^ 2 := by
  Hint "`constructor` で二方向に分けます。"
  constructor
  Hint "順方向です。`intro h` で偶数を仮定します。"
  intro h
  Hint "`rw [even_iff_two_dvd] at {h}` で仮定を2の倍数にします。"
  rw [even_iff_two_dvd] at h
  Hint "`rcases {h} with ⟨k, hk⟩` で n = 2*k を得ます。"
  rcases h with ⟨k, hk⟩
  Hint "n² = 4*k² なので `use {k} ^ 2` を使います。"
  use k ^ 2
  Hint "`rw [{hk}]` で n を置き換えます。"
  rw [hk]
  Hint "`ring` で順方向を証明します。"
  ring
  Hint "逆方向です。`intro h` で4 ∣ n² を仮定します。"
  intro h
  Hint "`apply TextII.evenOfSquare n` でゴールを Even (n²) にします。"
  apply TextII.evenOfSquare n
  Hint "`apply TextII.evenOfFour (n ^ 2)` でゴールを4 ∣ n² にします。"
  apply TextII.evenOfFour (n ^ 2)
  Hint "`exact {h}` で証明を終えます。"
  exact h

NewTheorem TextII.evenOfSquare

Conclusion "
逆方向の推論は 4 ∣ n² → Even (n²) → Even n です。`apply` でこの流れを逆にたどりました。偶数であることは必要条件でも十分条件でもあります。
"
