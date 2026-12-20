import Game.Topics.OrderRelations

World "OrderRelations"
Level 36
Title "二元集合の冪集合は全順序でない"

Introduction "
最大元と最小元が両方あると、どの二元も比較できるでしょうか。`TextII.X2 = {1, 2}` の冪集合で調べます。

第25問の `Or.inl rfl` と `Or.inr rfl` が、ここでは数 1 と 2 の所属を示します。第35問でそれぞれの一点集合を冪集合の元にできます。
"

/-- 二元集合の冪集合は全順序でない。 -/
Statement : ¬ (∀ S ∈ Set.powerset TextII.X2, ∀ T ∈ Set.powerset TextII.X2, S ⊆ T ∨ T ⊆ S) := by
  Hint "冪集合で任意の二元が比較可能だと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "まず一つ目の数が `TextII.X2` に入ることを、所属の選言の左側で示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : (1 : ℕ) ∈ TextII.X2 := Or.inl rfl`"
  have h1 : (1 : ℕ) ∈ TextII.X2 := Or.inl rfl
  Hint (strict := true) "もう一つの数について、今度は選言の右側を使って所属を示します。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : (2 : ℕ) ∈ TextII.X2 := Or.inr rfl`"
  have h2 : (2 : ℕ) ∈ TextII.X2 := Or.inr rfl
  Hint (strict := true) "第35問を最初の所属に適用して、数から冪集合の元を作りましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hs : (\{1} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 1 {h1}`"
  have hs : ({1} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 1 h1
  Hint (strict := true) "もう一つの所属にも第35問を使うと、比較したい二集合がそろいます。"
  Hint (hidden := true) (strict := true) "入力例　`have ht : (\{2} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 2 {h2}`"
  have ht : ({2} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 2 h2
  Hint (strict := true) "比較可能性を二つの一点集合に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} _ {hs} _ {ht} with hst | hts`"
  rcases h _ hs _ ht with hst | hts
  Hint (strict := true) "第一の場合は 1 が 2 の一点集合に属します。"
  Hint (hidden := true) (strict := true) "入力例　`have he : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp ({hst} (Set.mem_singleton_iff.mpr rfl))`"
  have he : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp (hst (Set.mem_singleton_iff.mpr rfl))
  Hint "1 と 2 は異なります。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint (strict := true) "第二の場合は 2 が 1 の一点集合に属します。"
  Hint (hidden := true) (strict := true) "入力例　`have he : (2 : ℕ) = 1 := Set.mem_singleton_iff.mp ({hts} (Set.mem_singleton_iff.mpr rfl))`"
  have he : (2 : ℕ) = 1 := Set.mem_singleton_iff.mp (hts (Set.mem_singleton_iff.mpr rfl))
  Hint "こちらも矛盾します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewDefinition TextII.X2
NewTheorem TextII.singletonSubset

Conclusion "
### 紙の証明
{1} と {2} はともに {1,2} の部分集合です。しかし 1 は {2} に入らず、2 は {1} に入りません。比較不能な二元があるので、この冪集合は全順序になりません。
"
