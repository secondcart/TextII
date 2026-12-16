import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 4
Title "可算集合の部分集合"

Introduction "可算集合の部分集合。各段階で仮定とゴールの対応を確認しましょう。"

/-- 可算集合の部分集合。 -/
Statement {α : Type*} [Countable α] (S : Set α) : S.Countable := by
  Hint "Sの元からなる部分型の可算性に変換します。"
  Hint (hidden := true) "入力例：`change Countable ↥S`。変数名は画面に合わせてください。"
  change Countable ↥S
  Hint "第17回の包含写像と前問の単射による可算性を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.countableOfInj (TextII.inclusion S) (TextII.inclusionInjective S)`。変数名は画面に合わせてください。"
  exact TextII.countableOfInj (TextII.inclusion S) (TextII.inclusionInjective S)

NewDefinition Set.Countable
NewTheorem TextII.countableOfInj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 Sの元からなる部分型の可算性に変換します。 Lean：`change Countable ↥S`\n2. 得られた証明を現在の結論に適用する。 第17回の包含写像と前問の単射による可算性を利用します。 Lean：`exact TextII.countableOfInj (TextII.inclusion S) (TextII.inclusionInjective S)`"
