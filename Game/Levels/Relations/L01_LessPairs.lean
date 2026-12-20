import Game.Topics.Relations

World "Relations"
Level 1
Title "順序対の集合：大小関係の成立"

Introduction "
第9回の直積を使って、二つの元の間の関係を表します。`TextII.lessPairs` は、第一成分が第二成分より小さい自然数の組をすべて集めた集合です。組のどちらの成分を左辺に置くでしょうか。
"

/-- 順序対の集合：大小関係の成立。 -/
Statement : ((1, 2) : ℕ × ℕ) ∈ TextII.lessPairs := by
  Hint "組の成分を順に取り出し、所属を自然数の不等式に読み替えましょう。"
  Hint (hidden := true) "入力例　`change (1 : ℕ) < 2`"
  change (1 : ℕ) < 2
  Hint "具体的な不等式を確認します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.lessPairs

Conclusion "
### 証明を振り返る
関係を順序対の集合として表すと、(1, 2) の所属は 1 < 2 と同じ意味です。左の数を第一成分に置きます。
"
