import Game.Topics.SetOperations

World "SetOperations"
Level 6
Title "共通部分は元の集合の部分集合"

Introduction "包含の定義は、左の任意の元が右にも属することです。"

/-- 共通部分は元の集合の部分集合。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) : A ∩ B ⊆ A := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x hx` で共通部分の任意の元を取ります。"
  intro x hx
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {hx} with ⟨ha, hb⟩` で所属を分解します。"
  rcases hx with ⟨ha, hb⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {ha}` で A への所属を示します。"
  exact ha

Conclusion "共通部分の元は必ず A の元でもあります。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 Lean：`intro x hx`\n2. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases hx with ⟨ha, hb⟩`\n3. 得られた証明を現在の結論に適用する。 Lean：`exact ha`"
