import Game.Topics.SetOperations

World "SetOperations"
Level 4
Title "共通部分への所属"

Introduction "共通部分への所属には両方の所属条件が必要です。"

/-- 共通部分への所属。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) (x : α) (ha : x ∈ A) (hb : x ∈ B) : x ∈ A ∩ B := by
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change {x} ∈ A ∧ {x} ∈ B` と展開します。"
  change x ∈ A ∧ x ∈ B
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二つの目標を作ります。"
  constructor
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {ha}` で A への所属を示します。"
  exact ha
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hb}` で B への所属を示します。"
  exact hb

Conclusion "連言の証明と同じです。別解は `exact ⟨ha, hb⟩` です。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 Lean：`change x ∈ A ∧ x ∈ B`\n2. 結論を構成する条件を個別に示す。 Lean：`constructor`\n3. 得られた証明を現在の結論に適用する。 Lean：`exact ha`\n4. 得られた証明を現在の結論に適用する。 Lean：`exact hb`"
