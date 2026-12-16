import Game.Topics.Sets

World "Sets"
Level 14
Title "空集合の一意性"

Introduction "
E と F がともに元を持たないと仮定します。空集合の存在自体ではなく、同じ型の元からなる空集合の一意性を証明します。集合の相互包含による等号を再利用します。
"

/-- 空集合の一意性。 -/
Statement {α : Type*} (E F : Set α) (hE : ∀ x : α, x ∉ E) (hF : ∀ x : α, x ∉ F) : E = F := by
  Hint (strict := true) "相手の集合に元がなくても示せる包含に注目します。双方向の包含から等号を得る向きを使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.eqIffSubsetBoth {E} {F}).mpr`"
  apply (TextII.eqIffSubsetBoth E F).mpr
  Hint (strict := true) "二つの包含に分けます。どちらも出発点に元がいないのが鍵です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "出発点の集合に属する元を仮に一つ取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "{E} には元がいないので、いまの所属と矛盾します。そこから相手への所属が従います。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim ({hE} {x} {hx})`"
  exact False.elim (hE x hx)
  -- 第3手と共通のヒント（変数名はゴールに合わせて表示）
  intro x hx
  -- 第4手と共通のヒント（変数名はゴールに合わせて表示）
  exact False.elim (hF x hx)

NewTheorem TextII.emptySubset Set.empty_subset

Conclusion "
### 証明を振り返る
E にも F にも元がなければ、どの元についても両方の所属条件が偽です。したがって所属条件は一致し、外延性によって E = F です。
"
