import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 24
Title "有限集合の直積への所属"

Introduction "
`TextII.exerciseA = {1, 2, 3}`、`TextII.exerciseB = {4, 5}` です。直積への所属はどちらの成分について、どの集合への所属を示せばよいでしょうか。第16問の考え方を、有限集合についての書き換えで試します。

順序対を成分ごとに調べる練習です。この問題では `decide` を使わずに進めましょう。
"

/-- 有限集合の直積への所属。 -/
Statement : (2, 5) ∈ TextII.exerciseA ×ˢ TextII.exerciseB := by
  Hint "有限集合の直積への所属を、各成分の所属の連言に書き換えます。"
  Hint (hidden := true) "入力例　`rw [Finset.mem_product]`"
  rw [Finset.mem_product]
  Hint "二成分の所属を別々に示しましょう。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "第一成分を含むべき有限集合の定義を開きます。"
  Hint (hidden := true) "入力例　`unfold TextII.exerciseA`"
  unfold TextII.exerciseA
  Hint "列挙への所属を等号の選言に書き換えます。"
  Hint (hidden := true) "入力例　`rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]`"
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  Hint "第一成分は先頭の候補ではありません。残りを見ます。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "残った二つから一致する方を選びます。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "同じ自然数の等号です。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl
  Hint "次に第二成分を含むべき有限集合の定義を開きます。"
  Hint (hidden := true) "入力例　`unfold TextII.exerciseB`"
  unfold TextII.exerciseB
  Hint "ここでも列挙への所属を等号の選言に書き換えます。"
  Hint (hidden := true) "入力例　`rw [Finset.mem_insert, Finset.mem_singleton]`"
  rw [Finset.mem_insert, Finset.mem_singleton]
  Hint "二つの候補のどちらかを示します。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "同じ自然数の等号です。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.exerciseA TextII.exerciseB
NewTheorem Finset.mem_product

DisabledTactic decide

Conclusion "
### 紙の証明
第一成分 2 は A の二番目の候補です。第二成分 5 は B の二番目の候補です。両方の所属が成り立つので (2,5) は直積に属します。
"
