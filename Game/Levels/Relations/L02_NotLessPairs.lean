import Game.Topics.Relations

World "Relations"
Level 2
Title "順序を逆にすると関係は成立しない"

Introduction "第一成分と第二成分を交換すると、関係が成立するとは限りません。"

/-- 順序を逆にすると関係は成立しない。表示された命題を証明してください。 -/
Statement : ((2, 1) : ℕ × ℕ) ∉ TextII.lessPairs := by
  Hint "非所属を大小関係の否定に変換します。 を実行します。"
  Hint (hidden := true) "非所属を大小関係の否定に変換します。`change ¬ ((2 : ℕ) < 1)` を実行します。"
  change ¬ ((2 : ℕ) < 1)
  Hint "2 < 1 が偽なので  で証明できます。"
  Hint (hidden := true) "2 < 1 が偽なので `norm_num` で証明できます。"
  norm_num


Conclusion "順序対の向きが関係の成立に影響します。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 Lean：`change ¬ ((2 : ℕ) < 1)`\n2. 具体的な数値を計算する。 Lean：`norm_num`"
