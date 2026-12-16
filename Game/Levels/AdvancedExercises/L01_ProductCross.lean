import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 1
Title "直積の成分を組み替える"

Introduction "
直積に二点が入っていれば、その第一成分と第二成分を取り替えた点も入ります。この性質を持たない集合を探すと全射性の反例が得られます。

直積の元は成分を独立に選び直しても所属します。
"

/-- 直積の成分を組み替える。 -/
Statement {α β : Type*} (S : Set α) (T : Set β) (a a' : α) (b b' : β) (h : (a,b) ∈ S ×ˢ T) (h' : (a',b') ∈ S ×ˢ T) : (a,b') ∈ S ×ˢ T := by
  Hint (strict := true) "直積の所属条件から二つの必要な情報を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{h}.1, {h'}.2⟩`"
  exact ⟨h.1, h'.2⟩

Conclusion "
### 証明を振り返る
直積では第一成分と第二成分の所属条件が独立です。一組目の第一成分と二組目の第二成分を合わせても、二条件は保たれます。
"
