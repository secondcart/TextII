import Game.Topics.Sets

World "Sets"
Level 8
Title "一点集合の包含と subst"

Introduction "
一点集合の元は、その唯一の要素に等しいです。`subst` は等号を利用して変数を置換し、関連する仮定も整理します。
"

/-- 一点集合の包含と subst。 -/
Statement : ({1} : Set ℤ) ⊆ {1, 2} := by
  Hint (strict := true) "左の一元集合から任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "左の集合に入れるのは 1 だけなので、選んだ元と 1 の等号を取り出せます。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {x} = 1 := Set.mem_singleton_iff.mp {hx}`"
  have heq : x = 1 := Set.mem_singleton_iff.mp hx
  Hint (strict := true) "その等号で元を 1 に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {x}`"
  subst x
  Hint (strict := true) "右の集合に 1 は明示されています。列挙の所属条件を簡約します。"
  Hint (hidden := true) (strict := true) "入力例　`simp`"
  simp

NewTactic subst

Conclusion "
### 証明を振り返る
左の集合から取った元は必ず 1 に等しく、右にも 1 が挙げられています。右に 2 という余分な元があっても、この向きの包含には影響しません。
"
