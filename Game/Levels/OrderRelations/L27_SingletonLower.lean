import Game.Topics.OrderRelations

World "OrderRelations"
Level 27
Title "確認問題：下界は空集合だけ"

Introduction "
上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

本文177ページの確認問題です。二つの一点集合の共通部分は空集合です。
"

/-- 確認問題：下界は空集合だけ。 -/
Statement (L : Set ℕ) : TextII.Lower (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 L ↔ L = ∅ := by
  Hint (strict := true) "同値を二方向に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{L} が下界だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "{L} は第一の一点集合に含まれます。途中で使う `{L} ⊆ \{1}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : {L} ⊆ (\{1} : Set ℕ) := {h} \{1} (Or.inl rfl)`"
  have h1 : L ⊆ ({1} : Set ℕ) := h {1} (Or.inl rfl)
  Hint (strict := true) "第二の一点集合にも含まれます。途中で使う `{L} ⊆ \{2}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : {L} ⊆ (\{2} : Set ℕ) := {h} \{2} (Or.inr rfl)`"
  have h2 : L ⊆ ({2} : Set ℕ) := h {2} (Or.inr rfl)
  Hint (strict := true) "双方向の包含から等号を示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint (strict := true) "{L} の元 x を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "第一の包含から {x} = 1 を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have he1 : {x} = 1 := Set.mem_singleton_iff.mp ({h1} {hx})`"
  have he1 : x = 1 := Set.mem_singleton_iff.mp (h1 hx)
  Hint (strict := true) "第二の包含から {x} = 2 を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have he2 : {x} = 2 := Set.mem_singleton_iff.mp ({h2} {hx})`"
  have he2 : x = 2 := Set.mem_singleton_iff.mp (h2 hx)
  Hint (strict := true) "矛盾を示します。"
  Hint (hidden := true) (strict := true) "入力例　`exfalso`"
  exfalso
  Hint (strict := true) "自然数 1 と 2 は異なります。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "空集合はどの集合にも含まれます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.empty_subset {L}`"
  exact Set.empty_subset L
  Hint (strict := true) "{L} = 空集合を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "{L} を空集合に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {L}`"
  subst L
  Hint (strict := true) "任意のブロック S を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro S hS`"
  intro S hS
  Hint (strict := true) "空集合は任意の集合に含まれます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.empty_subset {S}`"
  exact Set.empty_subset S

NewTheorem TextII.singletonSup

Conclusion "
### 証明を振り返る
下界 L に元があれば、それは同時に 1 と 2 に等しくなります。よって L は空で、実際に空集合は両方の部分集合です。
"
