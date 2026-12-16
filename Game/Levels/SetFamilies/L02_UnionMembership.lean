import Game.Topics.SetFamilies

World "SetFamilies"
Level 2
Title "添字付き和集合の所属条件"

Introduction "A : ι → Set α は添字の型 ι から集合への関数です。x は α の元、i は ι の元です。和集合への所属は、少なくとも一つの添字が存在することです。"

/-- 添字付き和集合の所属条件。表示された命題を証明してください。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) : x ∈ (⋃ i, A i) ↔ ∃ i, x ∈ A i := by
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact Set.mem_iUnion` でMathlibの所属条件の定理を使います。"
  exact Set.mem_iUnion

NewTheorem Set.mem_iUnion

Conclusion "二項の和集合の選言が、任意個の場合は存在量化になります。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 Lean：`exact Set.mem_iUnion`"
