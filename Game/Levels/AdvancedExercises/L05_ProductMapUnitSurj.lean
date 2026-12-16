import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 5
Title "片方が一元集合なら全射になる"

Introduction "一般には全射でないという主張は、すべての場合で全射でないという主張ではありません。空の型の場合も全射です。"

/-- 片方が一元集合なら全射になる。 -/
Statement (β : Type*) : Function.Surjective (TextII.productMap (α := Unit) (β := β)) := by
  Hint "任意の終域の集合を取ります。"
  Hint (hidden := true) "入力例：`intro C`。変数名は画面に合わせてください。"
  intro C
  Hint "第一成分は唯一の元なので第二成分の条件を取り出します。"
  Hint (hidden := true) "入力例：`refine ⟨(Set.univ, \\{b : β | ((), b) ∈ C}), ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨(Set.univ, {b : β | ((), b) ∈ C}), ?_⟩
  Hint "集合の外延性を使います。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "順序対を二つの元に分解します。"
  Hint (hidden := true) "入力例：`intro p`。変数名は画面に合わせてください。"
  intro p
  Hint "順序対の成分を取り出します。"
  Hint (hidden := true) "入力例：`rcases p with ⟨a,b⟩`。変数名は画面に合わせてください。"
  rcases p with ⟨a,b⟩
  Hint "Unit の元は一つしかありません。"
  Hint (hidden := true) "入力例：`cases a`。変数名は画面に合わせてください。"
  cases a
  Hint "直積と逆方向の所属条件を具体化します。"
  Hint (hidden := true) "入力例：`change (() ∈ (Set.univ : Set Unit) ∧ ((),b) ∈ C) ↔ ((),b) ∈ C`。変数名は画面に合わせてください。"
  change (() ∈ (Set.univ : Set Unit) ∧ ((),b) ∈ C) ↔ ((),b) ∈ C
  Hint "全体集合への所属を整理します。"
  Hint (hidden := true) "入力例：`simp`。変数名は画面に合わせてください。"
  simp

NewTheorem TextII.productMapNotSurj

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の終域の集合を取ります。 Lean：`intro C`\n2. 現在のゴールに対応する証明操作を行う。 第一成分は唯一の元なので第二成分の条件を取り出します。 Lean：`refine ⟨(Set.univ, {b : β | ((), b) ∈ C}), ?_⟩`\n3. 結論を導く定理の前提を新たな目標とする。 集合の外延性を使います。 Lean：`apply Set.ext`\n4. 仮定を置くか、任意の対象を固定する。 順序対を二つの元に分解します。 Lean：`intro p`\n5. 仮定を分解し、必要な証人や条件を取り出す。 順序対の成分を取り出します。 Lean：`rcases p with ⟨a,b⟩`\n6. 現在のゴールに対応する証明操作を行う。 Unit の元は一つしかありません。 Lean：`cases a`\n7. 定義上等しい具体的な式に読み替える。 直積と逆方向の所属条件を具体化します。 Lean：`change (() ∈ (Set.univ : Set Unit) ∧ ((),b) ∈ C) ↔ ((),b) ∈ C`\n8. 指定された規則で式を簡約する。 全体集合への所属を整理します。 Lean：`simp`"
