import Game.Topics.OrderRelations

World "OrderRelations"
Level 22
Title "集合に属する上限なら最大元"

Introduction "上限が集合の元であるという条件を加えます。"

/-- 集合に属する上限なら最大元。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.SupIn R B s) (hmem : s ∈ B) : TextII.GreatestIn R B s := by
  Hint "所属と上界性が最大元の定義そのものです。"
  Hint (hidden := true) "入力例：`exact ⟨hmem, hs.1⟩`。変数名は画面に合わせてください。"
  exact ⟨hmem, hs.1⟩

NewTheorem TextII.greatestSup

Conclusion "上限と最大元の違いは所属条件です。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 所属と上界性が最大元の定義そのものです。 Lean：`exact ⟨hmem, hs.1⟩`"
