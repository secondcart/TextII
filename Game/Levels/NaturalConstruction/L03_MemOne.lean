import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 3
Title "1 の唯一の元は0"

Introduction "0 は空集合、1 は空集合を唯一の元として持つ集合です。存在を仮定した z と s を使って所属条件を証明します。"

/-- 1 の唯一の元は0。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.oneOf z s) ↔ x = z := by
  Hint "1 の定義を展開します。"
  Hint (hidden := true) "入力例：`change E x (s z) ↔ x = z`。変数名は画面に合わせてください。"
  change E x (s z) ↔ x = z
  Hint "後者の所属条件を使います。"
  Hint (hidden := true) "入力例：`rw [hs z x]`。変数名は画面に合わせてください。"
  rw [hs z x]
  Hint (strict := true) "0 は元を持ちません。"
  Hint (hidden := true) "入力例：`have hn : ¬ E x z := hz x`。変数名は画面に合わせてください。"
  have hn : ¬ E x z := hz x
  Hint "偽との選言を簡約します。"
  Hint (hidden := true) "入力例：`simp [hn]`。変数名は画面に合わせてください。"
  simp [hn]

NewDefinition TextII.oneOf
NewTheorem TextII.memSuccOfMem

Conclusion "1 の唯一の元は0を証明できました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 1 の定義を展開します。 Lean：`change E x (s z) ↔ x = z`\n2. 等式または同値を用いて書き換える。 後者の所属条件を使います。 Lean：`rw [hs z x]`\n3. 後で利用する中間結果を証明する。 0 は元を持ちません。 Lean：`have hn : ¬ E x z := hz x`\n4. 指定された規則で式を簡約する。 偽との選言を簡約します。 Lean：`simp [hn]`"
