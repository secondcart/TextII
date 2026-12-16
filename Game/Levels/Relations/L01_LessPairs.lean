import Game.Topics.Relations

World "Relations"
Level 1
Title "順序対の集合：大小関係の成立"

Introduction "二項関係は直積の部分集合です。lessPairs は自然数全体で第一成分が第二成分より小さい順序対を集めます。教科書の有限集合上の関係とは範囲が異なります。"

/-- 順序対の集合：大小関係の成立。表示された命題を証明してください。 -/
Statement : ((1, 2) : ℕ × ℕ) ∈ TextII.lessPairs := by
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (1 : ℕ) < 2` で所属条件を展開します。"
  change (1 : ℕ) < 2
  Hint "具体的な数値を計算する。"
  Hint (hidden := true) "具体的な不等式を `norm_num` で確認します。"
  norm_num

NewDefinition TextII.lessPairs

Conclusion "順序対の所属を不等式へ翻訳できました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 Lean：`change (1 : ℕ) < 2`\n2. 具体的な数値を計算する。 Lean：`norm_num`"
