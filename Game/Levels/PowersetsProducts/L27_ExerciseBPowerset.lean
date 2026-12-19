import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 27
Title "部分集合にならない有限集合"

Introduction "
B の元は 4 と 5 です。任意の有限集合 S が 6 を含むと仮定します。S が B の冪集合の元ではないことを証明しましょう。第9問のように冪集合の所属を包含に直し、B の元の候補を調べます。
"

/-- 部分集合にならない有限集合。 -/
Statement (S : Finset ℕ) (h : 6 ∈ S) : S ∉ TextII.exerciseB.powerset := by
  Hint "S が冪集合に属すると仮定して矛盾を導きましょう。"
  Hint (hidden := true) "入力例　`intro hS`"
  intro hS
  Hint "仮定の冪集合への所属を包含に書き換えます。"
  Hint (hidden := true) "入力例　`rw [Finset.mem_powerset] at {hS}`"
  rw [Finset.mem_powerset] at hS
  Hint (strict := true) "包含と S の元についての仮定を組み合わせ、B への所属を記録します。"
  Hint (hidden := true) (strict := true) "入力例　`have h6 : 6 ∈ TextII.exerciseB := {hS} {h}`"
  have h6 : 6 ∈ TextII.exerciseB := hS h
  Hint "B の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.exerciseB at {h6}`"
  unfold TextII.exerciseB at h6
  Hint "有限集合への所属を等号の選言に変えます。"
  Hint (hidden := true) "入力例　`rw [Finset.mem_insert, Finset.mem_singleton] at {h6}`"
  rw [Finset.mem_insert, Finset.mem_singleton] at h6
  Hint "どちらの候補でも矛盾することを示します。"
  Hint (hidden := true) "入力例　`rcases {h6} with h4 | h5`"
  rcases h6 with h4 | h5
  Hint "第一の候補の等号を数値として確認しましょう。"
  Hint (hidden := true) "入力例　`norm_num at {h4}`"
  norm_num at h4
  Hint "第二の候補の等号も成立しません。"
  Hint (hidden := true) "入力例　`norm_num at {h5}`"
  norm_num at h5

Conclusion "
### 紙の証明
S が B の部分集合なら、S の元 6 は B の元にもなります。しかし B の元は 4 と 5 だけで、6 はどちらにも等しくありません。したがって S は B の冪集合に属しません。
"
