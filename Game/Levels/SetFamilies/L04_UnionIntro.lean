import Game.Topics.SetFamilies

World "SetFamilies"
Level 4
Title "和集合への所属：添字を選ぶ"

Introduction "既に x ∈ A j が分かっています。存在量化の証人として j を使いましょう。"

/-- 和集合への所属：添字を選ぶ。表示された命題を証明してください。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hj : x ∈ A j) : x ∈ (⋃ i, A i) := by
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Set.mem_iUnion]` でゴールを存在量化に変えます。"
  rw [Set.mem_iUnion]
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact ⟨{j}, {hj}⟩` で添字と所属の証明を組にします。"
  exact ⟨j, hj⟩

Conclusion "一つの添字を与えれば和集合への所属が示せます。\n\n### 証明の流れとLeanの対応\n1. 等式または同値を用いて書き換える。 Lean：`rw [Set.mem_iUnion]`\n2. 得られた証明を現在の結論に適用する。 Lean：`exact ⟨j, hj⟩`"
