import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 3
Title "1 の唯一の元は0"

Introduction "
0 は空集合、1 は空集合を唯一の元として持つ集合です。存在を仮定した z と s を使って所属条件を証明します。
"

/-- 1 の唯一の元は0。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.oneOf z s) ↔ x = z := by
  Hint (strict := true) "1 の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {E} {x} ({s} {z}) ↔ {x} = {z}`"
  change E x (s z) ↔ x = z
  Hint (strict := true) "後者の所属条件を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hs} {z} {x}]`"
  rw [hs z x]
  Hint (strict := true) "0 は元を持ちません。途中で使う `¬{E} {x} {z}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : ¬ {E} {x} {z} := {hz} {x}`"
  have hn : ¬ E x z := hz x
  Hint (strict := true) "偽との選言を簡約します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [{hn}]`"
  simp [hn]

NewDefinition TextII.oneOf
NewTheorem TextII.memSuccOfMem

Conclusion "
### 証明を振り返る
0 には元がありません。その後者である 1 を作るときに加わる 0 自身が、1 の唯一の元です。
"
