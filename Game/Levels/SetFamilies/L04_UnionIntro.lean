import Game.Topics.SetFamilies

World "SetFamilies"
Level 4
Title "和集合への所属：添字を選ぶ"

Introduction "既に x ∈ A j が分かっています。存在量化の証人として j を使いましょう。"

/-- 和集合への所属：添字を選ぶ。表示された命題を証明してください。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hj : x ∈ A j) : x ∈ (⋃ i, A i) := by
  Hint "`rw [Set.mem_iUnion]` でゴールを存在量化に変えます。"
  rw [Set.mem_iUnion]
  Hint "`exact ⟨{j}, {hj}⟩` で添字と所属の証明を組にします。"
  exact ⟨j, hj⟩

Conclusion "一つの添字を与えれば和集合への所属が示せます。"
