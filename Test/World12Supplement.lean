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

/-! ## 第16問　真部分集合のハッセ図

第14問で扱ったものを含め、図の上にある三つの集合を一つの定理から得ます。
どの一点集合も、別の元を加えれば真部分集合のまま大きくなります。 -/
namespace World12Supplement

abbrev incl (S T : Set ℕ) : Prop := S ⊆ T

example (a : ℕ) (ha : a ∈ TextII.X3) :
    TextII.MaximalIn incl (TextII.properSets TextII.X3) (TextII.X3 \ {a}) :=
  TextII.omitMaximal _ a ha

-- 第14問の極大元が最大元の条件を満たさないことを明示します。
example :
    TextII.MaximalIn incl (TextII.properSets TextII.X3) (TextII.X3 \ {3}) ∧
    ¬ TextII.GreatestIn incl (TextII.properSets TextII.X3) (TextII.X3 \ {3}) := by
  constructor
  · apply TextII.omitMaximal
    norm_num [TextII.X3]
  · intro hm
    exact TextII.omitTwoNotSubset (hm.2 _ (TextII.omitProper _ 2 (by norm_num [TextII.X3])))

-- 台集合を Set ℕ 全体に取ると、真部分集合全体の上限は X3 です。
example : TextII.SupIn incl (TextII.properSets TextII.X3) TextII.X3 := by
  constructor
  · intro S hS
    exact hS.1
  · intro U hU x hx
    have h1 := hU _ (TextII.omitProper TextII.X3 1 (by norm_num [TextII.X3]))
    have h2 := hU _ (TextII.omitProper TextII.X3 2 (by norm_num [TextII.X3]))
    by_cases he : x = 1
    · subst x
      exact h2 ⟨hx, by norm_num⟩
    · apply h1
      refine ⟨hx, ?_⟩
      intro h
      exact he (Set.mem_singleton_iff.mp h)

/-! ## 第28問　上界の範囲

4 を加えても上界ですが、これで上限にはなりません。 -/
example : TextII.Upper incl TextII.singletons12 {1, 2, 4} ∧
    ¬ TextII.SupIn incl TextII.singletons12 {1, 2, 4} := by
  constructor
  · apply (TextII.singletonUpperIff _).mpr
    simp
  · intro hs
    have h := hs.2 _ TextII.singletonSup.1
    have hx : (4 : ℕ) ∈ ({1, 2} : Set ℕ) := h (by simp)
    norm_num at hx

example (L : Set ℕ) : TextII.Lower incl TextII.singletons12 L ↔ L = ∅ :=
  TextII.singletonLowerIff L

example : TextII.InfIn incl TextII.singletons12 ∅ := TextII.singletonInf

/-! ## 第32問　上限が区間に属するか -/
theorem closedGreatest :
    TextII.GreatestIn (fun x y : ℝ => x ≤ y) (Set.Icc 0 1) 1 := by
  constructor
  · exact ⟨zero_le_one, le_rfl⟩
  · intro x hx
    exact hx.2

example : TextII.SupIn (fun x y : ℝ => x ≤ y) (Set.Icc 0 1) 1 :=
  TextII.greatestSup closedGreatest

example : ¬ ∃ m, TextII.GreatestIn (fun x y : ℝ => x ≤ y) (Set.Ioo 0 1) m := by
  rintro ⟨m, hm⟩
  rcases TextII.intervalWitness m hm.1.2 with ⟨x, hx, hmx⟩
  exact (not_lt_of_ge (hm.2 x hx)) hmx

/-! ## 第41問　4 と 6 のどちらも極大

候補が集合に属することを確かめ、真に上にある元が存在すると仮定します。
候補自身は不等号に反し、もう一方の元は整除の条件に反します。 -/
theorem maximalFour : TextII.MaximalIn TextII.dvdOrder TextII.B46 TextII.p4 := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro ⟨b, hb, hd, hne⟩
  rcases hb with h | h
  · exact hne h.symm
  · subst b
    exact (by decide : ¬ (4 : ℕ) ∣ 6) hd

theorem maximalSix : TextII.MaximalIn TextII.dvdOrder TextII.B46 TextII.p6 := by
  refine ⟨Or.inr rfl, ?_⟩
  rintro ⟨b, hb, hd, hne⟩
  rcases hb with h | h
  · subst b
    exact (by decide : ¬ (6 : ℕ) ∣ 4) hd
  · exact hne h.symm

example (m : TextII.PosNat) :
    TextII.MaximalIn TextII.dvdOrder TextII.B46 m ↔ m = TextII.p4 ∨ m = TextII.p6 := by
  constructor
  · intro hm
    exact hm.1
  · intro h
    rcases h with rfl | rfl
    · exact maximalFour
    · exact maximalSix

end World12Supplement
