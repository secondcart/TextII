import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 21
Title "有限集合への変換で元の集合を復元する"

Introduction "変換で所属情報が失われないことを確認します。"

/-- 有限集合への変換で元の集合を復元する。 -/
Statement {α : Type*} (S : TextII.FiniteSubsets α) : (TextII.finiteSubsetToFinset S : Set α) = S.val := by
  Hint "有限集合への変換の定義を展開します。"
  Hint (hidden := true) "入力例：`change (S.property.toFinset : Set α) = S.val`。変数名は画面に合わせてください。"
  change (S.property.toFinset : Set α) = S.val
  Hint "往復変換の既存定理を適用します。"
  Hint (hidden := true) "入力例：`exact Set.Finite.coe_toFinset S.property`。変数名は画面に合わせてください。"
  exact Set.Finite.coe_toFinset S.property

NewDefinition TextII.FiniteSubsets TextII.finiteSubsetToFinset
NewTheorem TextII.reviewFinsetCountable Set.Finite.coe_toFinset

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 有限集合への変換の定義を展開します。 Lean：`change (S.property.toFinset : Set α) = S.val`\n2. 得られた証明を現在の結論に適用する。 往復変換の既存定理を適用します。 Lean：`exact Set.Finite.coe_toFinset S.property`"
