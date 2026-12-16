import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 17
Title "一点集合の逆像は二点になる"

Introduction "
平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

平方写像は全単射ではありませんが、一点集合の逆像は求められます。
"

/-- 一点集合の逆像は二点になる。 -/
Statement : TextII.squareMap ⁻¹' ({4} : Set ℝ) = ({-2, 2} : Set ℝ) := by
  Hint (strict := true) "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の入力 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "逆像と一点集合の所属を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {x} ^ 2 = 4 ↔ {x} ∈ (\{-2, 2} : Set ℝ)`"
  change x ^ 2 = 4 ↔ x ∈ ({-2, 2} : Set ℝ)
  Hint (strict := true) "二点集合の所属を二つの等号の選言に変換します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Set.mem_insert_iff, Set.mem_singleton_iff]`"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint (strict := true) "同値を二方向に分けます。最初は `{x} ^ 2 = 4 → {x} = -2 ∨ {x} = 2` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "平方が4であると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "平方の上界を得ます。途中で使う `{x} ^ 2 ≤ 4` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : {x} ^ 2 ≤ 4 := by nlinarith only [{h}]`"
  have h1 : x ^ 2 ≤ 4 := by nlinarith only [h]
  Hint (strict := true) "{x} の上下の境界を得ます。途中で使う `-2 ≤ {x} ∧ {x} ≤ 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hb := (TextII.sqLeTwo {x}).mp {h1}`"
  have hb := (TextII.sqLeTwo x).mp h1
  Hint (strict := true) "平方の下界を得ます。途中で使う `2 ^ 2 ≤ {x} ^ 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : (2 : ℝ) ^ 2 ≤ {x} ^ 2 := by nlinarith only [{h}]`"
  have h2 : (2 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith only [h]
  Hint (strict := true) "{x} が負側または正側の範囲に入ることを得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hc := (TextII.boundLeSq {x} 2 (by norm_num)).mp {h2}`"
  have hc := (TextII.boundLeSq x 2 (by norm_num)).mp h2
  Hint (strict := true) "負側と正側に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hc} with hn | hp`"
  rcases hc with hn | hp
  Hint (strict := true) "負側では {x} = -2 を示します。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "二つの境界から等号が従います。"
  Hint (hidden := true) (strict := true) "入力例　`linarith only [{hb}.1, {hn}]`"
  linarith only [hb.1, hn]
  Hint (strict := true) "正側では {x} = 2 を示します。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "二つの境界から等号が従います。"
  Hint (hidden := true) (strict := true) "入力例　`linarith only [{hb}.2, {hp}]`"
  linarith only [hb.2, hp]
  Hint (strict := true) "逆方向：{x} が -2 または 2 に等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二つの場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with hn | hp`"
  rcases h with hn | hp
  Hint (strict := true) "{x} を -2 に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {x}`"
  subst x
  Hint (strict := true) "負の数の平方を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num
  Hint (strict := true) "{x} を 2 に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {x}`"
  subst x
  Hint (strict := true) "正の数の平方を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
x² = 4 の解は −2 と 2 です。出力が一点に限られていても、単射でない写像の逆像には複数の点が入り得ます。
"
