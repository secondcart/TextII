import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 5
Title "可算無限性の定義"

Introduction "可算無限性の定義。各段階で仮定とゴールの対応を確認しましょう。"

/-- 可算無限性の定義。 -/
Statement (α : Type*) : TextII.CountablyInfinite α ↔ Nonempty (ℕ ≃ α) := by
  Hint "前回の濃度の一致の定義を展開すると同じ命題になります。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.CountablyInfinite
NewTheorem TextII.subsetCountable

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 前回の濃度の一致の定義を展開すると同じ命題になります。 Lean：`rfl`"
