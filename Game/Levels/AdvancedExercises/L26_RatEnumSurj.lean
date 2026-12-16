import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 26
Title "選んだ有理数の列挙は全射"

Introduction "
有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

この選び方は一般に計算可能な列挙アルゴリズムを与えません。
"

/-- 選んだ有理数の列挙は全射。 -/
Statement : Function.Surjective TextII.ratEnum := by
  Hint (strict := true) "存在証明から選んだ写像の性質を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Classical.choose_spec TextII.reviewRatEnumeration`"
  exact Classical.choose_spec TextII.reviewRatEnumeration

NewDefinition TextII.ratEnum
NewTheorem TextII.reviewRatEnumeration

Conclusion "
### 証明を振り返る
列挙の存在から選んだ写像は、すべての有理数を値に持つという性質を備えています。任意の有理数を指定してその番号を取り出せます。
"
