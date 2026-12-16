import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 24
Title "A × B の列挙"

Introduction "
TextII.exerciseA は 1,2,3、TextII.exerciseB は 4,5 からなる有限集合です。各第一成分に対して二つの第二成分があります。
"

/-- A × B の列挙。 -/
Statement : TextII.exerciseA.product TextII.exerciseB = ({(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)} : Finset (ℕ × ℕ)) := by
  Hint (strict := true) "六つの順序対を列挙した有限集合と実際の直積の等号を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

NewDefinition TextII.exerciseA TextII.exerciseB

Conclusion "
### 紙の証明
第一成分を 1, 2, 3 のどれかに固定し、それぞれに第二成分 4, 5 を組み合わせます。どの順序対もこのどれかに一致し、列挙した六組はすべて直積に属します。
"
