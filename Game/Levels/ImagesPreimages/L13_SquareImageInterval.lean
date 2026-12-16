import Game.Doc.Support
import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 13
Title "区間の像：負の平方根を選ぶ一般形"

Introduction "
平方写像の例と区間の問題で同じ証明を使えるよう、0 ≤ s ≤ r の閉区間 [-r,s] の像を求めます。正の平方根は s を超える場合があるので、負の平方根を選びます。
"

/-- 区間の像：負の平方根を選ぶ一般形。 -/
Statement (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r) : TextII.squareMap '' Set.Icc (-r) s = Set.Icc 0 (r ^ 2) := by
  Hint (strict := true) "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の出力 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "像と二つの閉区間の所属条件を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Set.mem_image, Set.mem_Icc, TextII.squareMap]`"
  simp only [Set.mem_image, Set.mem_Icc, TextII.squareMap]
  Hint (strict := true) "同値の二方向を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左から右：像への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "入力 x と上下の境界、出力の等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨x, ⟨hl, hu⟩, heq⟩`"
  rcases h with ⟨x, ⟨hl, hu⟩, heq⟩
  Hint (strict := true) "{x} ≤ {s} ≤ {r} を使います。途中で使う `{x} ≤ {r}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hur : {x} ≤ {r} := by linarith`"
  have hur : x ≤ r := by linarith
  Hint (strict := true) "平方の上界を一般定理で得ます。途中で使う `{x} ^ 2 ≤ {r} ^ 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hb : {x} ^ 2 ≤ {r} ^ 2 := (TextII.sqLeBound {x} {r} {hr}).mpr ⟨{hl}, {hur}⟩`"
  have hb : x ^ 2 ≤ r ^ 2 := (TextII.sqLeBound x r hr).mpr ⟨hl, hur⟩
  Hint (strict := true) "平方は非負です。途中で使う `0 ≤ {x} ^ 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : 0 ≤ {x} ^ 2 := sq_nonneg {x}`"
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  Hint (strict := true) "{y} の下界と上界を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{y} は平方なので非負です。"
  Hint (hidden := true) (strict := true) "入力例　`nlinarith only [{hn}, {heq}]`"
  nlinarith only [hn, heq]
  Hint (strict := true) "平方の上界と等号から {y} の上界を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`nlinarith only [{hb}, {heq}]`"
  nlinarith only [hb, heq]
  Hint (strict := true) "右から左：{y} が閉区間に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "{y} の非負性と上界を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hy0, hyr⟩`"
  rcases h with ⟨hy0, hyr⟩
  Hint (strict := true) "平方根は非負です。途中で使う `0 ≤ √{y}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hroot : 0 ≤ Real.sqrt {y} := Real.sqrt_nonneg {y}`"
  have hroot : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  Hint (strict := true) "{y} が非負なので平方根の二乗は {y} です。"
  Hint (hidden := true) (strict := true) "入力例　`have hsq : (Real.sqrt {y}) ^ 2 = {y} := Real.sq_sqrt {hy0}`"
  have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy0
  Hint (strict := true) "負の平方根の平方も r² 以下です。途中で使う `(-√{y}) ^ 2 ≤ {r} ^ 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hb : (-Real.sqrt {y}) ^ 2 ≤ {r} ^ 2 := by nlinarith only [{hsq}, {hyr}]`"
  have hb : (-Real.sqrt y) ^ 2 ≤ r ^ 2 := by nlinarith only [hsq, hyr]
  Hint (strict := true) "負の平方根の上下の境界を得ます。途中で使う `-{r} ≤ -√{y} ∧ -√{y} ≤ {r}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hx := (TextII.sqLeBound (-Real.sqrt {y}) {r} {hr}).mp {hb}`"
  have hx := (TextII.sqLeBound (-Real.sqrt y) r hr).mp hb
  Hint (strict := true) "証人に負の平方根を選び、残る上界と出力の等号を示します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨-Real.sqrt {y}, ⟨{hx}.1, ?_⟩, ?_⟩`"
  refine ⟨-Real.sqrt y, ⟨hx.1, ?_⟩, ?_⟩
  Hint (strict := true) "負の平方根は 0 以下で、{s} は非負です。"
  Hint (hidden := true) (strict := true) "入力例　`linarith only [{hroot}, {hs}]`"
  linarith only [hroot, hs]
  Hint (strict := true) "負の平方根の平方は {y} です。"
  Hint (hidden := true) (strict := true) "入力例　`nlinarith only [{hsq}]`"
  nlinarith only [hsq]

NewTheorem TextII.sqLeTwo TextII.oneLeSq Set.mem_Icc

Conclusion "
### 証明を振り返る
区間の負の側は −r まで延びています。0 ≤ y ≤ r² なら −√y が必ず区間内にあるので、正の側が短くてもすべての y を実現できます。
"
