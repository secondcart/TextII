import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 1
Title "直積の成分を組み替える"

Introduction "直積の元は成分を独立に選び直しても所属します。"

/-- 直積の成分を組み替える。 -/
Statement {α β : Type*} (S : Set α) (T : Set β) (a a' : α) (b b' : β) (h : (a,b) ∈ S ×ˢ T) (h' : (a',b') ∈ S ×ˢ T) : (a,b') ∈ S ×ˢ T := by
  Hint "直積の所属条件から二つの必要な情報を選びます。"
  Hint (hidden := true) "入力例：`exact ⟨h.1, h'.2⟩`。変数名は画面に合わせてください。"
  exact ⟨h.1, h'.2⟩


Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 直積の所属条件から二つの必要な情報を選びます。 Lean：`exact ⟨h.1, h'.2⟩`"
