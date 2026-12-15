import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 17
Title "演習24.3(1)-B：集合から添字が一意に決まる"

Introduction "演習24.3(1)-B：集合から添字が一意に決まる。仮定と証明目標を確認しましょう。"

/-- 演習24.3(1)-B：集合から添字が一意に決まる。 -/
Statement : Function.Injective TextII.adjacentFamily := by
  Hint "二つの添字の集合が等しいと仮定します。"
  intro n m h
  Hint "n は自分の集合に属します。"
  have hn : n ∈ TextII.adjacentFamily n := TextII.adjacentChoice n
  Hint "m も自分の集合に属します。"
  have hm : m ∈ TextII.adjacentFamily m := TextII.adjacentChoice m
  Hint "集合の等号で n の所属を書き換えます。"
  rw [h] at hn
  Hint "逆向きに m の所属を書き換えます。"
  rw [← h] at hm
  Hint "所属を具体的な二元集合の形にします。"
  change n ∈ ({m, m + 1} : Set ℕ) at hn
  Hint "もう一方の所属も同様です。"
  change m ∈ ({n, n + 1} : Set ℕ) at hm
  Hint "自然数の等号の選言に直します。"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  Hint "逆方向の所属も等号の選言に直します。"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  Hint "両方の選言から n=m が従います。"
  omega

NewTheorem TextII.adjacentChoice

Conclusion "同じ集合に対して異なる添字を割り当てることはありません。集合そのものを入力としても、小さい方を選ぶ規則は矛盾なく定まります。"
