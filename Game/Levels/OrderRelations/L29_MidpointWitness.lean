import Game.Topics.OrderRelations

World "OrderRelations"
Level 29
Title "開区間：上界候補より大きい点を作る"

Introduction "
端点を含まない区間でも上限や下限は存在します。候補と端点の中点を取ると、より鋭い評価を探せます。

u が負の場合もあるので max u 0 を使います。中点を選ぶ数学的な理由を考えます。
"

/-- 開区間：上界候補より大きい点を作る。 -/
Statement (u : ℝ) (hu : u < 1) : ∃ x ∈ Set.Ioo (0 : ℝ) 1, u < x := by
  Hint (strict := true) "0 と {u} の大きい方は非負です。途中で使う `0 ≤ max {u} 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h0 : (0 : ℝ) ≤ max {u} 0 := le_max_right {u} 0`"
  have h0 : (0 : ℝ) ≤ max u 0 := le_max_right u 0
  Hint (strict := true) "その値は {u} 以上です。途中で使う `{u} ≤ max {u} 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : {u} ≤ max {u} 0 := le_max_left {u} 0`"
  have h1 : u ≤ max u 0 := le_max_left u 0
  Hint (strict := true) "0 は 1 より小さいという既存定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hz : (0 : ℝ) < 1 := zero_lt_one`"
  have hz : (0 : ℝ) < 1 := zero_lt_one
  Hint (strict := true) "{u} も 0 も 1 未満なので最大値も 1 未満です。"
  Hint (hidden := true) (strict := true) "入力例　`have ht : max {u} 0 < 1 := max_lt_iff.mpr ⟨{hu}, {hz}⟩`"
  have ht : max u 0 < 1 := max_lt_iff.mpr ⟨hu, hz⟩
  Hint (strict := true) "最大値と 1 の中点を証人に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨(max {u} 0 + 1) / 2, ?_, ?_⟩`"
  refine ⟨(max u 0 + 1) / 2, ?_, ?_⟩
  Hint (strict := true) "開区間への所属を二つの不等式に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "中点が正であることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith
  Hint (strict := true) "中点が 1 より小さいことを示します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith
  Hint (strict := true) "中点は {u} より大きいことを示します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem le_max_right le_max_left max_lt_iff zero_lt_one TextII.singletonInf

Conclusion "
### 証明を振り返る
u < 1 なら、0 と u の大きいほうと 1 の中点は開区間内にあり、u を超えます。先に 0 と比べることで u が負の場合も扱えます。
"
