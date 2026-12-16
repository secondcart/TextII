import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 5
Title "演習25.1(1)：3 の元は0、1、2"

Introduction "演習25.1(1)：3 の元は0、1、2。仮定と証明目標を確認しましょう。"

/-- 演習25.1(1)：3 の元は0、1、2。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.threeOf z s) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s := by
  Hint "3 を2の後者に直します。"
  Hint (hidden := true) "入力例：`change E x (s (TextII.twoOf z s)) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s`。変数名は画面に合わせてください。"
  change E x (s (TextII.twoOf z s)) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s
  Hint "後者の所属条件を利用します。"
  Hint (hidden := true) "入力例：`rw [hs (TextII.twoOf z s) x]`。変数名は画面に合わせてください。"
  rw [hs (TextII.twoOf z s) x]
  Hint "2 の所属条件を代入します。"
  Hint (hidden := true) "入力例：`rw [TextII.memTwo E z s hz hs x]`。変数名は画面に合わせてください。"
  rw [TextII.memTwo E z s hz hs x]

NewDefinition TextII.threeOf
NewTheorem TextII.memTwo

Conclusion "3 は0、1、2を元に持ちます。0は空集合、1は0だけを含む集合、2は0と1を含む集合なので、これらを代入すれば空集合と中括弧だけの表示になります。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 3 を2の後者に直します。 Lean：`change E x (s (TextII.twoOf z s)) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s`\n2. 等式または同値を用いて書き換える。 後者の所属条件を利用します。 Lean：`rw [hs (TextII.twoOf z s) x]`\n3. 等式または同値を用いて書き換える。 2 の所属条件を代入します。 Lean：`rw [TextII.memTwo E z s hz hs x]`"
