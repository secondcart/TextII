import Game.Topics.Implications

World "Implications"
Level 16
Title "演習3.7(2)：必要十分条件"

Introduction "
今度は n が偶数であることが n² が4の倍数であるための必要十分条件となることを示します。順方向は具体的な証人、逆方向は二つの証明済みの定理を組み合わせます。
"

/-- 演習3.7(2)：必要十分条件。表示された命題を証明してください。 -/
Statement (n : ℤ) : Even n ↔ 4 ∣ n ^ 2 := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "順方向です。`intro h` で偶数を仮定します。"
  intro h
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [even_iff_two_dvd] at {h}` で仮定を2の倍数にします。"
  rw [even_iff_two_dvd] at h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨k, hk⟩` で n = 2*k を得ます。"
  rcases h with ⟨k, hk⟩
  Hint "n² = 4*k² なので  を使います。"
  Hint (hidden := true) "n² = 4*k² なので `use {k} ^ 2` を使います。"
  use k ^ 2
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [{hk}]` で n を置き換えます。"
  rw [hk]
  Hint "環の演算規則で多項式の等式を確認する。"
  Hint (hidden := true) "`ring` で順方向を証明します。"
  ring
  Hint "逆方向です。 で4 ∣ n² を仮定します。"
  Hint (hidden := true) "逆方向です。`intro h` で4 ∣ n² を仮定します。"
  intro h
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply TextII.evenOfSquare n` でゴールを Even (n²) にします。"
  apply TextII.evenOfSquare n
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply TextII.evenOfFour (n ^ 2)` でゴールを4 ∣ n² にします。"
  apply TextII.evenOfFour (n ^ 2)
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {h}` で証明を終えます。"
  exact h

NewTheorem TextII.evenOfSquare

Conclusion "
逆方向の推論は 4 ∣ n² → Even (n²) → Even n です。`apply` でこの流れを逆にたどりました。偶数であることは必要条件でも十分条件でもあります。
"
