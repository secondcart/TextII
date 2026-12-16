import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 17
Title "集合から添字が一意に決まる"

Introduction "
候補の中から一つを指定する規則が書ければ、その規則が本当に候補を返すことを確かめるだけで選択関数を作れます。

途中で `n ∈ TextII.adjacentFamily n` が分かると、どの条件に使えるでしょうか。
"

/-- 集合から添字が一意に決まる。 -/
Statement : Function.Injective TextII.adjacentFamily := by
  Hint "二つの添字の集合が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro n m h`"
  intro n m h
  Hint (strict := true) "{n} は自分の集合に属します。途中で使う `{n} ∈ TextII.adjacentFamily {n}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : {n} ∈ TextII.adjacentFamily {n} := TextII.adjacentChoice {n}`"
  have hn : n ∈ TextII.adjacentFamily n := TextII.adjacentChoice n
  Hint (strict := true) "{m} も自分の集合に属します。途中で使う `{m} ∈ TextII.adjacentFamily {m}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hm : {m} ∈ TextII.adjacentFamily {m} := TextII.adjacentChoice {m}`"
  have hm : m ∈ TextII.adjacentFamily m := TextII.adjacentChoice m
  Hint "集合の等号で {n} の所属を書き換えます。"
  Hint (hidden := true) "入力例　`rw [{h}] at {hn}`"
  rw [h] at hn
  Hint "逆向きに {m} の所属を書き換えます。"
  Hint (hidden := true) "入力例　`rw [← {h}] at {hm}`"
  rw [← h] at hm
  Hint "所属を具体的な二元集合の形にします。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) "入力例　`change {n} ∈ (\{{m}, {m} + 1} : Set ℕ) at {hn}`"
  change n ∈ ({m, m + 1} : Set ℕ) at hn
  Hint "もう一方の所属も同様です。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) "入力例　`change {m} ∈ (\{{n}, {n} + 1} : Set ℕ) at {hm}`"
  change m ∈ ({n, n + 1} : Set ℕ) at hm
  Hint "自然数の等号の選言に直します。"
  Hint (hidden := true) "入力例　`rw [Set.mem_insert_iff, Set.mem_singleton_iff] at {hn}`"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  Hint "逆方向の所属も等号の選言に直します。"
  Hint (hidden := true) "入力例　`rw [Set.mem_insert_iff, Set.mem_singleton_iff] at {hm}`"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  Hint "両方の選言から {n}={m} が従います。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.adjacentChoice

Conclusion "
### 紙の証明
n と m に対応する集合が等しいとする。n は m または m+1 に等しいから m ≤ n である。同様に m は n または n+1 に等しいから n ≤ m である。よって n = m となる。
"
