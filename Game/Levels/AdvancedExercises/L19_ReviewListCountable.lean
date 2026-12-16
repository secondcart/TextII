import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 19
Title "可算型の有限列全体は可算"

Introduction "
有限部分集合は元を順に並べて有限列にできます。順番を忘れる写像が全射になることと、重複を除いた集合への対応が単射になることを使い分けます。

各長さに分ける可算和の議論を思い出しましょう。
"

/-- 可算型の有限列全体は可算。 -/
Statement (α : Type*) [Countable α] : Countable (List α) := by
  Hint (strict := true) "有限列全体の可算性を表す既存の型クラスを利用します。"
  Hint (hidden := true) (strict := true) "入力例　`infer_instance`"
  infer_instance

NewTheorem TextII.listToFiniteSetSurj

Conclusion "
### 証明を振り返る
長さを一つ固定した有限列は、可算型の有限個の直積で表せます。長さは自然数で尽くせるため、すべての有限列を合わせても可算です。
"
