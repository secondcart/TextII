import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 47
Title "定理19.7：可算個の可算集合の和"

Introduction "定理19.7：可算個の可算集合の和。各段階で仮定とゴールの対応を確認しましょう。"

/-- 定理19.7：可算個の可算集合の和。 -/
Statement {α ι : Type*} [Countable ι] (A : ι → Set α) (hA : ∀ i, (A i).Countable) : (⋃ i, A i).Countable := by
  Hint "各集合の可算性を和集合の定理に渡します。"
  Hint (hidden := true) "入力例：`exact Set.countable_iUnion hA`。変数名は画面に合わせてください。"
  exact Set.countable_iUnion hA

NewTheorem Set.countable_iUnion

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 各集合の可算性を和集合の定理に渡します。 Lean：`exact Set.countable_iUnion hA`"
