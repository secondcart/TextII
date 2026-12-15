import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 5
Title "片方が一元集合なら全射になる"

Introduction "一般には全射でないという主張は、すべての場合で全射でないという主張ではありません。空の型の場合も全射です。"

/-- 片方が一元集合なら全射になる。 -/
Statement (β : Type*) : Function.Surjective (TextII.productMap (α := Unit) (β := β)) := by
  Hint "任意の終域の集合を取ります。"
  intro C
  Hint "第一成分は唯一の元なので第二成分の条件を取り出します。"
  refine ⟨(Set.univ, {b : β | ((), b) ∈ C}), ?_⟩
  Hint "集合の外延性を使います。"
  apply Set.ext
  Hint "順序対を二つの元に分解します。"
  intro p
  Hint "順序対の成分を取り出します。"
  rcases p with ⟨a,b⟩
  Hint "Unit の元は一つしかありません。"
  cases a
  Hint "直積と逆方向の所属条件を具体化します。"
  change (() ∈ (Set.univ : Set Unit) ∧ ((),b) ∈ C) ↔ ((),b) ∈ C
  Hint "全体集合への所属を整理します。"
  simp

NewTheorem TextII.productMapNotSurj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
