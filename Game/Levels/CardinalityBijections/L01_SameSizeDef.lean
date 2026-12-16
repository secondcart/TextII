import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 1
Title "濃度の一致の定義"

Introduction "集合そのものの等号と濃度の一致は異なります。SameSize は全単射の存在を表す命題です。"

/-- 濃度の一致の定義。 -/
Statement {α β : Type*} : TextII.SameSize α β ↔ Nonempty (α ≃ β) := by
  Hint "SameSize の定義を読むと両辺は定義上同じです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.SameSize

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 SameSize の定義を読むと両辺は定義上同じです。 Lean：`rfl`"
