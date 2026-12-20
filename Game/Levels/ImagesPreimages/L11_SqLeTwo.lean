import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 11
Title "原点を中心とする閉区間の像の範囲"

Introduction "
[−r, r] のどこから出発しても、二乗した値が [0, r²] に入ることを示します。第6問の同値を使うと、像の入力を探す代わりに、与えられた入力をどう調べられるでしょうか。
"

/-- 原点を中心とする閉区間の像の範囲。 -/
Statement (r : ℝ) (hr : 0 ≤ r) : TextII.squareMap '' Set.Icc (-r) r ⊆ Set.Icc 0 (r ^ 2) := by
  Hint "第6問の同値で、像についての包含を逆像についての包含に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.imageSubsetIff]`"
  rw [TextII.imageSubsetIff]
  Hint "元の区間から任意の入力を取り、その所属条件を仮定します。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "逆像と閉区間の定義を読み、二乗の下界と上界の連言にします。"
  Hint (hidden := true) "入力例　`change 0 ≤ {x} ^ 2 ∧ {x} ^ 2 ≤ {r} ^ 2`"
  change 0 ≤ x ^ 2 ∧ x ^ 2 ≤ r ^ 2
  Hint "二つの端点に対応する条件を分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "どの実数を二乗しても成り立つ不等式を使います。"
  Hint (hidden := true) "入力例　`exact sq_nonneg {x}`"
  exact sq_nonneg x
  Hint "第9問の同値に、区間への所属 {hx} を渡すのはどちらの向きですか。"
  Hint (hidden := true) "入力例　`exact (TextII.sqLeBound {x} {r} {hr}).mpr {hx}`"
  exact (TextII.sqLeBound x r hr).mpr hx

NewTheorem TextII.boundLeSq TextII.imageSubsetIff

Conclusion "
### 証明を振り返る
第6問で包含を入力の条件に直しました。x² は非負で、上界は第9問の逆方向から従います。この向きの計算は排中律なしでできます。これで像の範囲を絞れましたが、区間のすべての点に届くかどうかはまだ別の問題です。
"
