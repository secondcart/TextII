import Game.Topics.SetFamilies

World "SetFamilies"
Level 8
Title "各集合は和集合に含まれる"

Introduction "包含の定義から、A j の任意の元が和集合に属することを示します。"

/-- 各集合は和集合に含まれる。表示された命題を証明してください。 -/
Statement {α ι : Type*} (A : ι → Set α) (j : ι) : A j ⊆ (⋃ i, A i) := by
  Hint "`intro x hx` で A j の任意の元を取ります。"
  intro x hx
  Hint "`rw [Set.mem_iUnion]` で存在量化にします。"
  rw [Set.mem_iUnion]
  Hint "`exact ⟨{j}, {hx}⟩` で証人を与えます。"
  exact ⟨j, hx⟩

Conclusion "添字 j が与えられていれば常にこの包含が成立します。"
