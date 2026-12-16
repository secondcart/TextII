import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 4
Title "2 の元は0と1"

Introduction "2 の元は0と1。仮定と証明目標を確認しましょう。"

/-- 2 の元は0と1。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.twoOf z s) ↔ x = z ∨ x = TextII.oneOf z s := by
  Hint "2 は1の後者です。"
  Hint (hidden := true) "入力例：`change E x (s (TextII.oneOf z s)) ↔ x = z ∨ x = TextII.oneOf z s`。変数名は画面に合わせてください。"
  change E x (s (TextII.oneOf z s)) ↔ x = z ∨ x = TextII.oneOf z s
  Hint "後者の所属条件に直します。"
  Hint (hidden := true) "入力例：`rw [hs (TextII.oneOf z s) x]`。変数名は画面に合わせてください。"
  rw [hs (TextII.oneOf z s) x]
  Hint "1 の所属条件を利用します。"
  Hint (hidden := true) "入力例：`rw [TextII.memOne E z s hz hs x]`。変数名は画面に合わせてください。"
  rw [TextII.memOne E z s hz hs x]

NewDefinition TextII.twoOf
NewTheorem TextII.memOne

Conclusion "2 の元は0と1を証明できました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 2 は1の後者です。 Lean：`change E x (s (TextII.oneOf z s)) ↔ x = z ∨ x = TextII.oneOf z s`\n2. 等式または同値を用いて書き換える。 後者の所属条件に直します。 Lean：`rw [hs (TextII.oneOf z s) x]`\n3. 等式または同値を用いて書き換える。 1 の所属条件を利用します。 Lean：`rw [TextII.memOne E z s hz hs x]`"
