import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 25
Title "AddEquivから加法の保存を取り出す"

Introduction "
AddEquiv は加法を保つ Equiv です。構造を含む型を用意すれば同じ性質を毎回証明し直す必要はありません。
"

/-- AddEquivから加法の保存を取り出す。 -/
Statement (m n : ℤ) : TextII.evenAddEquiv (m + n) = TextII.evenAddEquiv m + TextII.evenAddEquiv n := by
  Hint (strict := true) "加法同型の加法保存の性質を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.evenAddEquiv.map_add {m} {n}`"
  exact TextII.evenAddEquiv.map_add m n

NewDefinition TextII.evenAddEquiv AddEquiv
NewTheorem TextII.evenInverseAdd

Conclusion "
### 証明を振り返る
加法同型には加法を保つという証明が含まれています。したがって和の像と像の和の等式を、同型の性質として直接使えます。
"
