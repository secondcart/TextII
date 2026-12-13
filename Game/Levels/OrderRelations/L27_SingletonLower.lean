import Game.Topics.OrderRelations

World "OrderRelations"
Level 27
Title "確認問題：下界は空集合だけ"

Introduction "本文177ページの確認問題です。二つの一点集合の共通部分は空集合です。"

/-- 確認問題：下界は空集合だけ。表示された命題を証明してください。 -/
Statement (L : Set ℕ) : TextII.Lower (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 L ↔ L = ∅ := by
  Hint "同値を二方向に分けます。"
  constructor
  Hint "L が下界だと仮定します。"
  intro h
  Hint "L は第一の一点集合に含まれます。"
  have h1 : L ⊆ ({1} : Set ℕ) := h {1} (Or.inl rfl)
  Hint "第二の一点集合にも含まれます。"
  have h2 : L ⊆ ({2} : Set ℕ) := h {2} (Or.inr rfl)
  Hint "双方向の包含から等号を示します。"
  apply Set.Subset.antisymm
  Hint "L の元 x を仮定します。"
  intro x hx
  Hint "第一の包含から x = 1 を得ます。"
  have he1 : x = 1 := Set.mem_singleton_iff.mp (h1 hx)
  Hint "第二の包含から x = 2 を得ます。"
  have he2 : x = 2 := Set.mem_singleton_iff.mp (h2 hx)
  Hint "矛盾を示します。"
  exfalso
  Hint "自然数 1 と 2 は異なります。"
  omega
  Hint "空集合はどの集合にも含まれます。"
  exact Set.empty_subset L
  Hint "L = 空集合を仮定します。"
  intro h
  Hint "L を空集合に置き換えます。"
  subst L
  Hint "任意のブロック S を取ります。"
  intro S hS
  Hint "空集合は任意の集合に含まれます。"
  exact Set.empty_subset S

NewTheorem TextII.singletonSup

Conclusion "下界全体は空集合だけを元とする集合です。"
