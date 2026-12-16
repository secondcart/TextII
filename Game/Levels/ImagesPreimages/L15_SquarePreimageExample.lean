import Game.Doc.Support
import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 15
Title "区間 [1,4] の逆像"

Introduction "
平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

像と異なり新しい入力を選ばず、固定した入力の所属条件を変形します。
"

/-- 区間 [1,4] の逆像。 -/
Statement : TextII.squareMap ⁻¹' Set.Icc (1 : ℝ) 4 = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2 := by
  Hint (strict := true) "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の入力 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "逆像・閉区間・和集合の所属を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_union, TextII.squareMap]`"
  simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_union, TextII.squareMap]
  Hint (strict := true) "平方の上下の不等式を一次不等式に変換します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.oneLeSq {x}, TextII.sqLeTwo {x}]`"
  rw [TextII.oneLeSq x, TextII.sqLeTwo x]
  Hint (strict := true) "同値の二方向を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左側の条件を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二つの範囲の選言と上下の境界を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨{h}, hl, hu⟩`"
  rcases h with ⟨h, hl, hu⟩
  Hint (strict := true) "負の側か正の側かで場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with hn | hp`"
  rcases h with hn | hp
  Hint (strict := true) "負の区間の所属を組み立てます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inl ⟨{hl}, {hn}⟩`"
  exact Or.inl ⟨hl, hn⟩
  Hint (strict := true) "正の区間の所属を組み立てます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inr ⟨{hp}, {hu}⟩`"
  exact Or.inr ⟨hp, hu⟩
  Hint (strict := true) "逆方向：二つの区間の和集合に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "どちらの区間に属するかを分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hl, hu⟩ | ⟨hl, hu⟩`"
  rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
  Hint (strict := true) "負の側では残りの上側の境界を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨Or.inl {hu}, {hl}, ?_⟩`"
  refine ⟨Or.inl hu, hl, ?_⟩
  Hint (strict := true) "{x} ≤ -1 なら {x} ≤ 2 です。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith
  Hint (strict := true) "正の側では残りの下側の境界を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨Or.inr {hl}, ?_, {hu}⟩`"
  refine ⟨Or.inr hl, ?_, hu⟩
  Hint (strict := true) "1 ≤ {x} なら -2 ≤ {x} です。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem Set.mem_preimage

Conclusion "
### 紙の証明
条件は 1 ≤ x² ≤ 4 です。上の制約は −2 ≤ x ≤ 2、下の制約は x ≤ −1 または 1 ≤ x に相当します。両方を満たすのは [−2,−1] と [1,2] の和集合です。
"
