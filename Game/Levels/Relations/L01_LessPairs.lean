import Game.Topics.Relations

World "Relations"
Level 1
Title "順序対の集合：大小関係の成立"

Introduction "
二項関係は直積の部分集合です。lessPairs は自然数全体で第一成分が第二成分より小さい順序対を集めます。有限集合上の関係とは範囲が異なります。
"

/-- 順序対の集合：大小関係の成立。 -/
Statement : ((1, 2) : ℕ × ℕ) ∈ TextII.lessPairs := by
  Hint (strict := true) "所属条件を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (1 : ℕ) < 2`"
  change (1 : ℕ) < 2
  Hint (strict := true) "具体的な不等式を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.lessPairs

Conclusion "
### 証明を振り返る
関係を順序対の集合として表すと、(1, 2) の所属は 1 < 2 と同じ意味です。左の数を第一成分に置きます。
"
