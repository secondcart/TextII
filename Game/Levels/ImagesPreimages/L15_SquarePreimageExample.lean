import Game.Doc.Support
import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 15
Title "区間 [1,4] の逆像"

Introduction "
第14問では入力の区間を指定しました。今度は出力を [1, 4] に指定します。二乗した値についての下限と上限は、それぞれ数直線のどこを残すでしょうか。第9・10問を必要な半径で使います。
"

/-- 区間 [1,4] の逆像。 -/
Statement : TextII.squareMap ⁻¹' Set.Icc (1 : ℝ) 4 = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2 := by
  Hint "集合の外延性で、任意の入力 x について左右の所属条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "逆像・閉区間・和集合の所属を展開します。"
  Hint (hidden := true) "入力例　`simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_union, TextII.squareMap]`"
  simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_union, TextII.squareMap]
  Hint (strict := true) "先に下限 1 を扱います。第10問でどの半径を使えばよいでしょうか。"
  Hint (hidden := true) (strict := true) "入力例　`have lower := TextII.boundLeSq {x} 1 (by norm_num)`"
  have lower := TextII.boundLeSq x 1 (by norm_num)
  Hint (strict := true) "変数の平方には触れず、定数の二乗だけを計算する等式を用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have hone : (1 : ℝ) ^ 2 = 1 := by norm_num`"
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  Hint "その等式で、下界についての同値の左辺を整えましょう。"
  Hint (hidden := true) "入力例　`rw [{hone}] at {lower}`"
  rw [hone] at lower
  Hint (strict := true) "上限 4 に対応する半径で第9問を使います。"
  Hint (hidden := true) (strict := true) "入力例　`have upper := TextII.sqLeBound {x} 2 (by norm_num)`"
  have upper := TextII.sqLeBound x 2 (by norm_num)
  Hint "上界に現れる定数の二乗を計算しましょう。"
  Hint (hidden := true) "入力例　`norm_num at {upper}`"
  norm_num at upper
  Hint "二つの同値で、平方の条件を入力についての条件に書き換えます。"
  Hint (hidden := true) "入力例　`rw [{lower}, {upper}]`"
  rw [lower, upper]
  Hint "同値の二方向を分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "左側の条件を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "二つの範囲の選言と上下の境界を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨{h}, hl, hu⟩`"
  rcases h with ⟨h, hl, hu⟩
  Hint "負の側か正の側かで場合分けします。"
  Hint (hidden := true) "入力例　`rcases {h} with hn | hp`"
  rcases h with hn | hp
  Hint "負の区間の所属を組み立てます。"
  Hint (hidden := true) "入力例　`exact Or.inl ⟨{hl}, {hn}⟩`"
  exact Or.inl ⟨hl, hn⟩
  Hint "正の区間の所属を組み立てます。"
  Hint (hidden := true) "入力例　`exact Or.inr ⟨{hp}, {hu}⟩`"
  exact Or.inr ⟨hp, hu⟩
  Hint "逆方向：二つの区間の和集合に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "どちらの区間に属するかを分けます。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hl, hu⟩ | ⟨hl, hu⟩`"
  rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
  Hint "負の側では残りの上側の境界を証明します。"
  Hint (hidden := true) "入力例　`refine ⟨Or.inl {hu}, {hl}, ?_⟩`"
  refine ⟨Or.inl hu, hl, ?_⟩
  Hint "{x} ≤ -1 なら {x} ≤ 2 です。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith
  Hint "正の側では残りの下側の境界を証明します。"
  Hint (hidden := true) "入力例　`refine ⟨Or.inr {hl}, ?_, {hu}⟩`"
  refine ⟨Or.inr hl, ?_, hu⟩
  Hint "1 ≤ {x} なら -2 ≤ {x} です。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTheorem Set.mem_preimage

Conclusion "
### 紙の証明
条件は 1 ≤ x² ≤ 4 です。第9問を半径 2 で使うと −2 ≤ x ≤ 2、第10問を半径 1 で使うと x ≤ −1 または 1 ≤ x です。両方を満たすのは [−2, −1] と [1, 2] の和集合です。入力の範囲を絞る向きでは両定理を通じて排中律を使いました。
"
