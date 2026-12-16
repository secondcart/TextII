import Game.Topics.OrderRelations

World "OrderRelations"
Level 36
Title "冪集合は全順序でない"

Introduction "
冪集合の元は部分集合です。ここでの「以下」を包含と読み替え、空集合・全体集合・一点集合の位置を比べてみましょう。

比較不能な二元を具体的に選びます。二つの一点集合を考えます。
"

/-- 冪集合は全順序でない。 -/
Statement : ¬ (∀ S ∈ Set.powerset TextII.X2, ∀ T ∈ Set.powerset TextII.X2, S ⊆ T ∨ T ⊆ S) := by
  Hint (strict := true) "冪集合で任意の二元が比較可能だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "1 は X2 の元です。途中で使う `1 ∈ TextII.X2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : (1 : ℕ) ∈ TextII.X2 := Or.inl rfl`"
  have h1 : (1 : ℕ) ∈ TextII.X2 := Or.inl rfl
  Hint (strict := true) "2 も X2 の元です。途中で使う `2 ∈ TextII.X2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : (2 : ℕ) ∈ TextII.X2 := Or.inr rfl`"
  have h2 : (2 : ℕ) ∈ TextII.X2 := Or.inr rfl
  Hint (strict := true) "1 の一点集合は X2 に含まれます。途中で使う `\{1} ∈ 𝒫 TextII.X2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hs : (\{1} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 1 {h1}`"
  have hs : ({1} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 1 h1
  Hint (strict := true) "2 の一点集合も X2 に含まれます。途中で使う `\{2} ∈ 𝒫 TextII.X2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have ht : (\{2} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 2 {h2}`"
  have ht : ({2} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 2 h2
  Hint (strict := true) "比較可能性を二つの一点集合に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} _ {hs} _ {ht} with hst | hts`"
  rcases h _ hs _ ht with hst | hts
  Hint (strict := true) "第一の場合は 1 が 2 の一点集合に属します。"
  Hint (hidden := true) (strict := true) "入力例　`have he : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp ({hst} (Set.mem_singleton_iff.mpr rfl))`"
  have he : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp (hst (Set.mem_singleton_iff.mpr rfl))
  Hint (strict := true) "1 と 2 は異なります。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "第二の場合は 2 が 1 の一点集合に属します。"
  Hint (hidden := true) (strict := true) "入力例　`have he : (2 : ℕ) = 1 := Set.mem_singleton_iff.mp ({hts} (Set.mem_singleton_iff.mpr rfl))`"
  have he : (2 : ℕ) = 1 := Set.mem_singleton_iff.mp (hts (Set.mem_singleton_iff.mpr rfl))
  Hint (strict := true) "こちらも矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewDefinition TextII.X2
NewTheorem TextII.singletonSubset

Conclusion "
### 紙の証明
{1} と {2} はともに {1,2} の部分集合です。しかし 1 は {2} に入らず、2 は {1} に入りません。比較不能な二元があるので、この冪集合は全順序になりません。
"
