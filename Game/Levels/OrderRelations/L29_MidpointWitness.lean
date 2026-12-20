import Game.Doc.CoreObjects
import Game.Topics.OrderRelations

World "OrderRelations"
Level 29
Title "開区間で上界候補を超える点を探す"

Introduction "
実数の開区間 `Set.Ioo 0 1` は `0 < x ∧ x < 1` を満たす点からなります。1 未満の実数 u をどこに置いても、区間内で u より大きい点を見つけられるでしょうか。u が負の場合にも使える選び方を考えましょう。
"

/-- 開区間で上界候補を超える点を探す。 -/
Statement (u : ℝ) (hu : u < 1) : ∃ x ∈ Set.Ioo (0 : ℝ) 1, u < x := by
  Hint (strict := true) "{u} が負でも正の点を選べるように、{u} と 0 の大きい方が 0 以上であることを確かめましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h0 : (0 : ℝ) ≤ max {u} 0 := le_max_right {u} 0`"
  have h0 : (0 : ℝ) ≤ max u 0 := le_max_right u 0
  Hint (strict := true) "その大きい方を超えれば {u} も超えます。その理由を不等式で用意しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : {u} ≤ max {u} 0 := le_max_left {u} 0`"
  have h1 : u ≤ max u 0 := le_max_left u 0
  Hint (strict := true) "0 は 1 より小さいという既存定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hz : (0 : ℝ) < 1 := zero_lt_one`"
  have hz : (0 : ℝ) < 1 := zero_lt_one
  Hint (strict := true) "{u} も 0 も 1 未満なので最大値も 1 未満です。"
  Hint (hidden := true) (strict := true) "入力例　`have ht : max {u} 0 < 1 := max_lt_iff.mpr ⟨{hu}, {hz}⟩`"
  have ht : max u 0 < 1 := max_lt_iff.mpr ⟨hu, hz⟩
  Hint "二つの値の間に、両端とは異なるどんな点を選べばよいでしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨(max {u} 0 + 1) / 2, ?_, ?_⟩`"
  refine ⟨(max u 0 + 1) / 2, ?_, ?_⟩
  Hint "開区間への所属を二つの不等式に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "選んだ点が正であることを示します。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith
  Hint "選んだ点が 1 より小さいことを示します。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith
  Hint "選んだ点は {u} より大きいことを示します。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewDefinition Max.max
NewTheorem le_max_right le_max_left max_lt_iff zero_lt_one TextII.singletonInf

Conclusion "
### 証明を振り返る
`v = max u 0` とおきます。`v < 1` なので、中点 `(v + 1) / 2` は v より大きく 1 より小さくなります。`0 ≤ v` かつ `u ≤ v` なので、選んだ点は開区間に属し u を超えます。
"
