import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 26
Title "選んだ有理数の列挙は全射"

Introduction "この選び方は一般に計算可能な列挙アルゴリズムを与えません。"

/-- 選んだ有理数の列挙は全射。 -/
Statement : Function.Surjective TextII.ratEnum := by
  Hint "存在証明から選んだ写像の性質を取り出します。"
  exact Classical.choose_spec TextII.reviewRatEnumeration

NewDefinition TextII.ratEnum
NewTheorem TextII.reviewRatEnumeration

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
