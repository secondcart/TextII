import Game.Topics.SetFamilies

World "SetFamilies"
Level 8
Title "各集合は和集合に含まれる"

Introduction "包含の定義から、A j の任意の元が和集合に属することを示します。"

/-- 各集合は和集合に含まれる。表示された命題を証明してください。 -/
Statement {α ι : Type*} (A : ι → Set α) (j : ι) : A j ⊆ (⋃ i, A i) := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x hx` で A j の任意の元を取ります。"
  intro x hx
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Set.mem_iUnion]` で存在量化にします。"
  rw [Set.mem_iUnion]
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact ⟨{j}, {hx}⟩` で証人を与えます。"
  exact ⟨j, hx⟩

Conclusion "添字 j が与えられていれば常にこの包含が成立します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 Lean：`intro x hx`\n2. 等式または同値を用いて書き換える。 Lean：`rw [Set.mem_iUnion]`\n3. 得られた証明を現在の結論に適用する。 Lean：`exact ⟨j, hx⟩`"
