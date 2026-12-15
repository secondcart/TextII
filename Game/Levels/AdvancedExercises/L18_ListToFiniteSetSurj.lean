import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 18
Title "有限列から有限集合への写像は全射"

Introduction "教科書の二進符号化・有限0–1列への単射とは別に、講座では有限列からの全射を利用します。"

/-- 有限列から有限集合への写像は全射。 -/
Statement (α : Type*) : Function.Surjective (TextII.listToFiniteSet (α := α)) := by
  Hint "一般の型の等号判定には古典論理を使います。"
  classical
  Hint "任意の有限集合を取ります。"
  intro S
  Hint "元を一度ずつ並べたリストを選びます。"
  refine ⟨S.toList, ?_⟩
  Hint "リストから有限集合に戻す計算を明示します。"
  change S.toList.toFinset = S
  Hint "有限集合に戻る既存の定理を利用します。"
  exact Finset.toList_toFinset S

NewDefinition TextII.listToFiniteSet
NewTheorem TextII.quotientRangeEquivValue Finset.toList_toFinset

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
