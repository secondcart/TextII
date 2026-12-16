import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 17
Title "演習24.3(1)-B：集合から添字が一意に決まる"

Introduction "演習24.3(1)-B：集合から添字が一意に決まる。仮定と証明目標を確認しましょう。"

/-- 演習24.3(1)-B：集合から添字が一意に決まる。 -/
Statement : Function.Injective TextII.adjacentFamily := by
  Hint "二つの添字の集合が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro n m h`。変数名は画面に合わせてください。"
  intro n m h
  Hint (strict := true) "n は自分の集合に属します。"
  Hint (hidden := true) "入力例：`have hn : n ∈ TextII.adjacentFamily n := TextII.adjacentChoice n`。変数名は画面に合わせてください。"
  have hn : n ∈ TextII.adjacentFamily n := TextII.adjacentChoice n
  Hint (strict := true) "m も自分の集合に属します。"
  Hint (hidden := true) "入力例：`have hm : m ∈ TextII.adjacentFamily m := TextII.adjacentChoice m`。変数名は画面に合わせてください。"
  have hm : m ∈ TextII.adjacentFamily m := TextII.adjacentChoice m
  Hint "集合の等号で n の所属を書き換えます。"
  Hint (hidden := true) "入力例：`rw [h] at hn`。変数名は画面に合わせてください。"
  rw [h] at hn
  Hint "逆向きに m の所属を書き換えます。"
  Hint (hidden := true) "入力例：`rw [← h] at hm`。変数名は画面に合わせてください。"
  rw [← h] at hm
  Hint "所属を具体的な二元集合の形にします。"
  Hint (hidden := true) "入力例：`change n ∈ (\\{m, m + 1} : Set ℕ) at hn`。変数名は画面に合わせてください。"
  change n ∈ ({m, m + 1} : Set ℕ) at hn
  Hint "もう一方の所属も同様です。"
  Hint (hidden := true) "入力例：`change m ∈ (\\{n, n + 1} : Set ℕ) at hm`。変数名は画面に合わせてください。"
  change m ∈ ({n, n + 1} : Set ℕ) at hm
  Hint "自然数の等号の選言に直します。"
  Hint (hidden := true) "入力例：`rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hn`。変数名は画面に合わせてください。"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  Hint "逆方向の所属も等号の選言に直します。"
  Hint (hidden := true) "入力例：`rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm`。変数名は画面に合わせてください。"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  Hint "両方の選言から n=m が従います。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.adjacentChoice

Conclusion "同じ集合に対して異なる添字を割り当てることはありません。集合そのものを入力としても、小さい方を選ぶ規則は矛盾なく定まります。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの添字の集合が等しいと仮定します。 Lean：`intro n m h`\n2. 後で利用する中間結果を証明する。 n は自分の集合に属します。 Lean：`have hn : n ∈ TextII.adjacentFamily n := TextII.adjacentChoice n`\n3. 後で利用する中間結果を証明する。 m も自分の集合に属します。 Lean：`have hm : m ∈ TextII.adjacentFamily m := TextII.adjacentChoice m`\n4. 等式または同値を用いて書き換える。 集合の等号で n の所属を書き換えます。 Lean：`rw [h] at hn`\n5. 等式または同値を用いて書き換える。 逆向きに m の所属を書き換えます。 Lean：`rw [← h] at hm`\n6. 定義上等しい具体的な式に読み替える。 所属を具体的な二元集合の形にします。 Lean：`change n ∈ ({m, m + 1} : Set ℕ) at hn`\n7. 定義上等しい具体的な式に読み替える。 もう一方の所属も同様です。 Lean：`change m ∈ ({n, n + 1} : Set ℕ) at hm`\n8. 等式または同値を用いて書き換える。 自然数の等号の選言に直します。 Lean：`rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hn`\n9. 等式または同値を用いて書き換える。 逆方向の所属も等号の選言に直します。 Lean：`rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm`\n10. 整数・自然数の線形算術を確認する。 両方の選言から n=m が従います。 Lean：`omega`"
