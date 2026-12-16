import Game.Doc.CoreObjects
import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 26
Title "直積の要素数"

Introduction "
元の集合の要素数は 3 と 2 です。直積の要素数の公式を再利用します。

ここで示すのは `(TextII.exerciseA.product TextII.exerciseB).card = 6` です。
"

/-- 直積の要素数。 -/
Statement : (TextII.exerciseA.product TextII.exerciseB).card = 6 := by
  Hint "直積の要素数の公式に続く等号を残します。"
  Hint (hidden := true) "入力例　`refine (Finset.card_product TextII.exerciseA TextII.exerciseB).trans ?_`"
  refine (Finset.card_product TextII.exerciseA TextII.exerciseB).trans ?_
  Hint "残った具体的な積の等号を計算します。"
  Hint (hidden := true) "入力例　`decide`"
  decide

NewTheorem «trans»
NewDefinition Trans.trans

Conclusion "
### 紙の証明
第一成分の選び方は三通りです。どの第一成分に対しても第二成分の選び方は二通りなので、積の法則から直積の要素数は 3 × 2 = 6 です。
"
