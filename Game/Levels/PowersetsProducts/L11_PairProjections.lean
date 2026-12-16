import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 11
Title "順序対の二つの成分"

Introduction "
順序対は位置を区別します。第一成分と第二成分は異なる型でも構いません。今回は自然数と Bool の組です。
"

/-- 順序対の二つの成分。 -/
Statement : ((3, true) : ℕ × Bool).1 = 3 ∧ ((3, true) : ℕ × Bool).2 = true := by
  Hint (strict := true) "二つの成分についての等号を別々に示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "第一成分を取り出せば 3 です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl
  Hint (strict := true) "第二成分を取り出せば true です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.powersetCard

Conclusion "
### 証明を振り返る
順序対 (3, true) は自然数と真理値を順に記録しています。成分を取り出すと、値とともにそれぞれの型も決まります。
"
