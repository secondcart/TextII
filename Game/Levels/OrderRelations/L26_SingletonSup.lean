import Game.Topics.OrderRelations

World "OrderRelations"
Level 26
Title "一点集合二つの上限"

Introduction "
上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

上界のうち最小の集合は 1 と 2 だけを含む集合です。
"

/-- 一点集合二つの上限。 -/
Statement : TextII.SupIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 ({1, 2} : Set ℕ) := by
  Hint (strict := true) "上界性と最小性に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "上界の必要十分条件を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.singletonUpperIff _).mpr`"
  apply (TextII.singletonUpperIff _).mpr
  Hint (strict := true) "1 と 2 の所属を示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "1 は二元集合に属します。"
  Hint (hidden := true) (strict := true) "入力例　`simp`"
  simp
  Hint (strict := true) "2 も二元集合に属します。"
  Hint (hidden := true) (strict := true) "入力例　`simp`"
  simp
  Hint (strict := true) "任意の上界 U と二元集合の元 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro U hU x hx`"
  intro U hU x hx
  Hint (strict := true) "{U} は 1 と 2 を含みます。途中で使う `1 ∈ {U} ∧ 2 ∈ {U}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h := (TextII.singletonUpperIff {U}).mp {hU}`"
  have h := (TextII.singletonUpperIff U).mp hU
  Hint (strict := true) "{x} が 1 か 2 かに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hx} with heq | heq`"
  rcases hx with heq | heq
  Hint (strict := true) "{x} を 1 に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {x}`"
  subst x
  Hint (strict := true) "{U} の第一の所属を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.1`"
  exact h.1
  Hint (strict := true) "{x} を 2 に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {x}`"
  subst x
  Hint (strict := true) "{U} の第二の所属を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.2`"
  exact h.2

NewTheorem TextII.singletonUpperIff

Conclusion "
### 証明を振り返る
{1, 2} は二つの一点集合を含み、それらを含むどの集合にも含まれます。この二つの包含の向きが上限を決めます。
"
