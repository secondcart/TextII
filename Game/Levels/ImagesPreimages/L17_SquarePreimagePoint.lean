import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 17
Title "一点集合の逆像は二点になる"

Introduction "
出力を 4 だけに絞ります。`x ^ 2 = 4` を上からと下からの二つの条件として読むと、第15問の計算で使った境界のうち、どの点だけが残りますか。
"

/-- 一点集合の逆像は二点になる。 -/
Statement : TextII.squareMap ⁻¹' ({4} : Set ℝ) = ({-2, 2} : Set ℝ) := by
  Hint "集合の外延性で、任意の入力 x について左右の所属条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "逆像と一点集合の所属を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) "入力例　`change {x} ^ 2 = 4 ↔ {x} ∈ (\{-2, 2} : Set ℝ)`"
  change x ^ 2 = 4 ↔ x ∈ ({-2, 2} : Set ℝ)
  Hint "二点集合の所属を二つの等号の選言に変換します。"
  Hint (hidden := true) "入力例　`rw [Set.mem_insert_iff, Set.mem_singleton_iff]`"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "同値を二方向に分けます。最初は `{x} ^ 2 = 4 → {x} = -2 ∨ {x} = 2` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "平方が4であると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "等式 {h} を、まず平方の上界として使える形にしましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : {x} ^ 2 ≤ 4 := by nlinarith only [{h}]`"
  have h1 : x ^ 2 ≤ 4 := by nlinarith only [h]
  Hint (strict := true) "第15問で使った半径 2 の上界を `TextII.sqLeTwo` にまとめました。どちらの向きで入力の範囲が分かりますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hb := (TextII.sqLeTwo {x}).mp {h1}`"
  have hb := (TextII.sqLeTwo x).mp h1
  Hint (strict := true) "次は反対向きの不等式です。4 を半径の二乗と見て、平方の下界を作りましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : (2 : ℝ) ^ 2 ≤ {x} ^ 2 := by nlinarith only [{h}]`"
  have h2 : (2 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith only [h]
  Hint (strict := true) "{x} が負側または正側の範囲に入ることを得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hc := (TextII.boundLeSq {x} 2 (by norm_num)).mp {h2}`"
  have hc := (TextII.boundLeSq x 2 (by norm_num)).mp h2
  Hint "負側と正側に分けます。"
  Hint (hidden := true) "入力例　`rcases {hc} with hn | hp`"
  rcases hc with hn | hp
  Hint "負側では {x} = -2 を示します。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "二つの境界から等号が従います。"
  Hint (hidden := true) "入力例　`linarith only [{hb}.1, {hn}]`"
  linarith only [hb.1, hn]
  Hint "正側では {x} = 2 を示します。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "二つの境界から等号が従います。"
  Hint (hidden := true) "入力例　`linarith only [{hb}.2, {hp}]`"
  linarith only [hb.2, hp]
  Hint "逆方向：{x} が -2 または 2 に等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "二つの場合に分けます。"
  Hint (hidden := true) "入力例　`rcases {h} with hn | hp`"
  rcases h with hn | hp
  Hint "{x} を -2 に置き換えます。"
  Hint (hidden := true) "入力例　`subst {x}`"
  subst x
  Hint "負の数の平方を計算します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num
  Hint "{x} を 2 に置き換えます。"
  Hint (hidden := true) "入力例　`subst {x}`"
  subst x
  Hint "正の数の平方を計算します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
x² = 4 なら −2 ≤ x ≤ 2 であり、同時に x ≤ −2 または 2 ≤ x です。残る二つの端点はどちらも二乗すると 4 になります。第9問を半径 2 で使った `TextII.sqLeTwo` と、第10問を通じて排中律を使いました。

### 紙で考える課題

実数の平方写像で、`{4}`、[1, 4]、[−4, −1] の逆像をそれぞれ数直線に描きましょう。端点を含むかにも注意してください。各逆像をもう一度写すと、最初の集合に戻りますか。
"
