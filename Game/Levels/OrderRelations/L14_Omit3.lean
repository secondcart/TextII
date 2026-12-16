import Game.Topics.OrderRelations

World "OrderRelations"
Level 14
Title "1,2 からなる極大元"

Introduction "
包含関係で集合を比べます。元をちょうど一つだけ除いた集合に、さらに元を加える余地があるかを考えてみましょう。

X3 から 3 を除くと 1,2 だけが残ります。
"

/-- 1,2 からなる極大元。 -/
Statement : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {3}) := by
  Hint (strict := true) "一般定理を適用します。除く元の所属だけが残ります。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.omitMaximal`"
  apply TextII.omitMaximal
  Hint (strict := true) "除く元 3 は 1,2,3 のいずれかです。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]`"
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]

NewDefinition TextII.X3
NewTheorem TextII.omitMaximal

Conclusion "
### 紙の証明
3 だけを除いた集合を真に大きくしようとすれば、残る 3 を加えるほかありません。それでは全体と一致します。したがって {1,2} は真部分集合の中で極大です。
"
