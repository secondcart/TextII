import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 22
Title "有限部分集合から有限集合への変換は単射"

Introduction "変換の単射性は元の情報が復元できることから従います。"

/-- 有限部分集合から有限集合への変換は単射。 -/
Statement (α : Type*) : Function.Injective (TextII.finiteSubsetToFinset (α := α)) := by
  Hint "二つの変換結果が等しいと仮定します。"
  intro S T h
  Hint "部分型の等号を集合の等号に帰着します。"
  apply Subtype.ext
  Hint "両辺を通常の集合に変換します。"
  have he : (TextII.finiteSubsetToFinset S : Set α) = (TextII.finiteSubsetToFinset T : Set α) := congrArg (fun U : Finset α => (U : Set α)) h
  Hint "往復変換によって元の集合の等号を得ます。"
  rw [TextII.finiteSubsetRoundtrip S, TextII.finiteSubsetRoundtrip T] at he
  Hint "その等号が目標です。"
  exact he

NewTheorem TextII.finiteSubsetRoundtrip

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
