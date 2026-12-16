import Game.Topics.Quantifiers

World "Quantifiers"
Level 3
Title "平方が9になる実数を選ぶ"

Introduction "
存在量化では任意の対象を取るのではなく、条件を満たす候補を自分で選びます。
"

/-- 平方が9になる実数を選ぶ。表示された命題を証明してください。 -/
Statement : ∃ x : ℝ, x ^ 2 = 9 := by
  Hint "3 を選び、条件をゴールとして残す  を使います。"
  Hint (hidden := true) "3 を選び、条件をゴールとして残す `refine ⟨3, ?_⟩` を使います。"
  refine ⟨3, ?_⟩
  Hint "3 の平方が9であることを  で確かめます。"
  Hint (hidden := true) "3 の平方が9であることを `norm_num` で確かめます。"
  norm_num

Conclusion "
`use` でも証人を選べますが、自動でゴールが閉じる場合があります。ここでは refine で証人の選択と検証を明確に分けました。
"
