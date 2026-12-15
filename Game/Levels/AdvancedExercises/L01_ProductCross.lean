import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 1
Title "直積の成分を組み替える"

Introduction "直積の元は成分を独立に選び直しても所属します。"

/-- 直積の成分を組み替える。 -/
Statement {α β : Type*} (S : Set α) (T : Set β) (a a' : α) (b b' : β) (h : (a,b) ∈ S ×ˢ T) (h' : (a',b') ∈ S ×ˢ T) : (a,b') ∈ S ×ˢ T := by
  Hint "直積の所属条件から二つの必要な情報を選びます。"
  exact ⟨h.1, h'.2⟩


Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
