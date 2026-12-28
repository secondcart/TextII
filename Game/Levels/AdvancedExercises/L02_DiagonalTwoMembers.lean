import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 2
Title "対角線上の二点を確かめる"

Introduction "
`Bool × Bool` の四点を正方形に並べると、二つの成分が等しい点はどこにありますか。

その二点を集めた集合が `TextII.diagonalTwo` です。`false` を 0、`true` を 1 と読んで位置を確かめましょう。
"

/-- 対角線上の二点を確かめる。 -/
Statement : (false,false) ∈ TextII.diagonalTwo ∧ (true,true) ∈ TextII.diagonalTwo := by
  Hint "`TextII.diagonalTwo` を開いて、それぞれの点が列挙した二点のどちらと一致するか調べましょう。"
  Hint (hidden := true) "入力例　`simp [TextII.diagonalTwo]`"
  simp [TextII.diagonalTwo]

NewDefinition TextII.diagonalTwo
NewTheorem TextII.productCross

Conclusion "
### 証明を振り返る
`(false, false)` と `(true, true)` は対角線上の二点です。どちらの所属も集合の定義から確かめられます。
"
