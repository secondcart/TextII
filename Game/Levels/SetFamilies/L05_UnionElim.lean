import Game.Topics.SetFamilies

World "SetFamilies"
Level 5
Title "和集合の所属から添字を取り出す"

Introduction "和集合への所属が仮定にあります。rw を仮定に適用する練習です。"

/-- 和集合の所属から添字を取り出す。表示された命題を証明してください。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) (hx : x ∈ (⋃ i, A i)) : ∃ j : ι, x ∈ A j := by
  Hint "`rw [Set.mem_iUnion] at {hx}` で仮定を存在命題へ変えます。"
  rw [Set.mem_iUnion] at hx
  Hint "`rcases {hx} with ⟨j, hj⟩` で証人と条件を取り出します。"
  rcases hx with ⟨j, hj⟩
  Hint "`exact ⟨{j}, {hj}⟩` で存在命題を構成します。"
  exact ⟨j, hj⟩

Conclusion "取り出した添字は任意に選んだのではなく、存在の仮定に基づく証人です。"
