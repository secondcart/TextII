import Game.Topics.SetFamilies

World "SetFamilies"
Level 5
Title "和集合の所属から添字を取り出す"

Introduction "和集合への所属が仮定にあります。rw を仮定に適用する練習です。"

/-- 和集合の所属から添字を取り出す。表示された命題を証明してください。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) (hx : x ∈ (⋃ i, A i)) : ∃ j : ι, x ∈ A j := by
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Set.mem_iUnion] at {hx}` で仮定を存在命題へ変えます。"
  rw [Set.mem_iUnion] at hx
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {hx} with ⟨j, hj⟩` で証人と条件を取り出します。"
  rcases hx with ⟨j, hj⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact ⟨{j}, {hj}⟩` で存在命題を構成します。"
  exact ⟨j, hj⟩

Conclusion "取り出した添字は任意に選んだのではなく、存在の仮定に基づく証人です。\n\n### 証明の流れとLeanの対応\n1. 等式または同値を用いて書き換える。 Lean：`rw [Set.mem_iUnion] at hx`\n2. 仮定を分解し、必要な証人や条件を取り出す。 Lean：`rcases hx with ⟨j, hj⟩`\n3. 得られた証明を現在の結論に適用する。 Lean：`exact ⟨j, hj⟩`"
