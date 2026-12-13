import Game.Topics.OrderRelations

-- 型クラスで与えられた通常の順序を使う。
example {α : Type*} [PartialOrder α] (a b : α)
    (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  exact le_antisymm hab hba

example {α : Type*} [LinearOrder α] (a b : α) : a ≤ b ∨ b ≤ a := by
  exact le_total a b

-- 正の自然数の部分型では0は元でない。
example (n : TextII.PosNat) : 0 < n.val := n.property

-- 最大元が存在しない具体例（X3）。
example : ¬ ∃ m, TextII.GreatestIn (fun S T : Set ℕ => S ⊆ T)
    (TextII.properSets TextII.X3) m := by
  apply TextII.noGreatestProper TextII.X3 1 2
  · norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]
  · norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide

-- 上限・下限は区間に属さない。
example : (1 : ℝ) ∉ Set.Ioo 0 1 := by
  intro h
  have hh : (1 : ℝ) < 1 := h.2
  linarith
example : (0 : ℝ) ∉ Set.Ioo 0 1 := by
  intro h
  have hh : (0 : ℝ) < 0 := h.1
  linarith
