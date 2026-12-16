import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 25
Title "B × A の列挙"

Introduction "
先ほどの A × B と順序を交換します。A は 1, 2, 3 から、B は 4, 5 からなる有限集合です。
"

/-- B × A の列挙。 -/
Statement : TextII.exerciseB.product TextII.exerciseA = ({(4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3)} : Finset (ℕ × ℕ)) := by
  Hint (strict := true) "第一成分を 4 と 5 の二通りに固定して、それぞれに合う第二成分をすべて挙げてください。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

Conclusion "
### 紙の証明
B × A は第一成分が 4 の三組 (4,1), (4,2), (4,3) と、5 の三組 (5,1), (5,2), (5,3) からなります。どの組も第一成分は B、第二成分は A に入ります。例えば (4,1) は A × B には入りません。
"
