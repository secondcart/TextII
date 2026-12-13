import Game.Topics.OrderRelations

World "OrderRelations"
Level 14
Title "例12.3：1,2 からなる極大元"

Introduction "X3 から 3 を除くと 1,2 だけが残ります。"

/-- 例12.3：1,2 からなる極大元。表示された命題を証明してください。 -/
Statement : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {3}) := by
  Hint "一般定理を適用します。除く元の所属だけが残ります。"
  apply TextII.omitMaximal
  Hint "除く元 3 は 1,2,3 のいずれかです。"
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]

NewDefinition TextII.X3
NewTheorem TextII.omitMaximal

Conclusion "三つの極大元はいずれも互いに比較不能です。"
