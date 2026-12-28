import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 19
Title "可算型の有限列全体は可算"

Introduction "
元に自然数で番号を振れるなら、長さの違うリストをまとめても番号を振れるでしょうか。
"

/-- 可算型の有限列全体は可算。 -/
Statement (α : Type*) [Countable α] : Countable (List α) := by
  Hint "`[Countable {α}]` をもとに、リストの可算性の証明を Lean に探してもらいましょう。"
  Hint (hidden := true) "入力例　`infer_instance`"
  infer_instance

NewTheorem TextII.listToFiniteSetSurj

Conclusion "
### 証明を振り返る
長さを固定すると、リストは可算集合の有限個の直積と対応します。長さは自然数なので、これらを合わせても可算です。Lean では `infer_instance` が `Countable (List α)` の既存の証明を見つけます。
"
