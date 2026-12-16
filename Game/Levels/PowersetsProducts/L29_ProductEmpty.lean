import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 29
Title "空集合との直積"

Introduction "
任意の集合 A と空集合との直積は空集合です。第二成分を選べないためです。外延性を一段だけ適用し、連言と False の問題に変換します。
"

/-- 空集合との直積。 -/
Statement {α β : Type*} (A : Set α) : Set.prod A (∅ : Set β) = (∅ : Set (α × β)) := by
  Hint (strict := true) "集合の外延性を一段適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の順序対 p を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro p`"
  intro p
  Hint (strict := true) "同値を二方向に分けます。最初は `{p} ∈ {A}.prod ∅ → {p} ∈ ∅` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "直積への所属条件を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "第二成分の条件は False なので矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.2`"
  exact h.2
  Hint (strict := true) "逆方向では False を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "矛盾から任意の命題が従います。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim {hf}`"
  exact False.elim hf

Conclusion "
### 紙の証明
仮に直積に元があると、その第二成分は空集合に属さなくてはなりません。これは不可能なので直積に元はありません。外延性によって直積は空集合と一致します。
"
