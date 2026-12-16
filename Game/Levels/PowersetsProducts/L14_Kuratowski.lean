import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 14
Title "補足：Kuratowski の構成と第一成分"

Introduction "
TextII.kuratowski a b は a の一点集合と a,b の集合を元とする集合です。通常の Prod とは別の構成です。ここでは完全な特徴付けではなく、第一成分 a が外側の集合のどの元にも属することを示します。
"

/-- 補足：Kuratowski の構成と第一成分。 -/
Statement {α : Type*} (a b : α) (S : Set α) (hS : S ∈ TextII.kuratowski a b) : a ∈ S := by
  Hint (strict := true) "定義を展開し、{S} が二つの候補のどちらかであることを表します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.kuratowski at {hS}`"
  unfold TextII.kuratowski at hS
  Hint (strict := true) "{S} が {a} の一点集合の場合と {a},{b} の集合の場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hS} with h1 | h2`"
  rcases hS with h1 | h2
  Hint (strict := true) "最初の場合は {S} を {a} の一点集合に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {S}`"
  subst S
  Hint (strict := true) "{a} は {a} だけからなる集合に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_singleton_iff.mpr rfl`"
  exact Set.mem_singleton_iff.mpr rfl
  Hint (strict := true) "次の場合は {S} を {a},{b} の集合に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {S}`"
  subst S
  Hint (strict := true) "{a} = {a} を示せば十分です。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "反射律で証明します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.kuratowski

Conclusion "
### 証明を振り返る
Kuratowski の組を構成する集合は {a} と {a, b} です。どちらにも a が属するので、a と b が等しい場合も同じ結論になります。
"
