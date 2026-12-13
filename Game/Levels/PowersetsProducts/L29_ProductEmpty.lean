import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 29
Title "演習9.7(3)：空集合との直積"

Introduction "任意の集合 A と空集合との直積は空集合です。第二成分を選べないためです。外延性を一段だけ適用し、連言と False の問題に変換します。"

/-- 演習9.7(3)：空集合との直積。表示された命題を証明してください。 -/
Statement {α β : Type*} (A : Set α) : Set.prod A (∅ : Set β) = (∅ : Set (α × β)) := by
  Hint "集合の外延性を一段適用します。"
  apply Set.ext
  Hint "任意の順序対 p を取ります。"
  intro p
  Hint "直積と空集合への所属を定義に従って連言と False に展開します。"
  change (p.1 ∈ A ∧ False) ↔ False
  Hint "同値を二方向に分けます。"
  constructor
  Hint "直積への所属条件を仮定します。"
  intro h
  Hint "第二成分の条件は False なので矛盾です。"
  exact h.2
  Hint "逆方向では False を仮定します。"
  intro hf
  Hint "矛盾から任意の命題が従います。"
  exact False.elim hf

Conclusion "空集合の冪集合は一点集合ですが、空集合との直積は空集合です。集合の元の型と所属条件を意識しましょう。"
