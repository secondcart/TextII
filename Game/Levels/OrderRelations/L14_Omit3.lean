import Game.Topics.OrderRelations

World "OrderRelations"
Level 14
Title "3 を除いた集合は極大元"

Introduction "
`TextII.X3 = {1, 2, 3}` とします。第13問を使って、3 を除いた集合が真部分集合の中で極大であることを確かめましょう。
"

/-- 3 を除いた集合は極大元。 -/
Statement : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {3}) := by
  Hint "一般定理を適用します。除く元の所属だけが残ります。"
  Hint (hidden := true) "入力例　`apply TextII.omitMaximal`"
  apply TextII.omitMaximal
  Hint "除く元 3 は 1,2,3 のいずれかです。"
  Hint (hidden := true) "入力例　`norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]`"
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]

NewDefinition TextII.X3
NewTheorem TextII.omitMaximal

Conclusion "
### 紙の証明
`{1, 2}` を真に大きくするには 3 を加えるしかなく、そうすると `{1, 2, 3}` 全体になります。したがって `{1, 2}` は真部分集合の中で極大です。
"
