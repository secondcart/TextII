import Game.Topics.OrderRelations

World "OrderRelations"
Level 16
Title "2,3 からなる極大元"

Introduction "
包含関係で集合を比べます。元をちょうど一つだけ除いた集合に、さらに元を加える余地があるかを考えてみましょう。

X3 から 1 を除くと 2,3 だけが残ります。
"

/-- 2,3 からなる極大元。 -/
Statement : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {1}) := by
  Hint (strict := true) "一般定理を適用します。除く元の所属だけが残ります。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.omitMaximal`"
  apply TextII.omitMaximal
  Hint (strict := true) "除く元 1 は 1,2,3 のいずれかです。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]`"
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]

Conclusion "
### 紙の証明
{2,3} は 1 を欠くため真部分集合です。これを真に含む部分集合は必ず 1 も含み、全体に一致します。よって {2,3} も極大で、極大元は一つとは限りません。
"
