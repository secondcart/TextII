import Game.Topics.OrderRelations

World "OrderRelations"
Level 14
Title "例12.3：1,2 からなる極大元"

Introduction "X3 から 3 を除くと 1,2 だけが残ります。"

/-- 例12.3：1,2 からなる極大元。表示された命題を証明してください。 -/
Statement : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {3}) := by
  Hint "一般定理を適用します。除く元の所属だけが残ります。"
  Hint (hidden := true) "入力例：`apply TextII.omitMaximal`。変数名は画面に合わせてください。"
  apply TextII.omitMaximal
  Hint "除く元 3 は 1,2,3 のいずれかです。"
  Hint (hidden := true) "入力例：`norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]`。変数名は画面に合わせてください。"
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]

NewDefinition TextII.X3
NewTheorem TextII.omitMaximal

Conclusion "三つの極大元はいずれも互いに比較不能です。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 一般定理を適用します。除く元の所属だけが残ります。 Lean：`apply TextII.omitMaximal`\n2. 具体的な数値を計算する。 除く元 3 は 1,2,3 のいずれかです。 Lean：`norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]`"
