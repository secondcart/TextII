import Game.Doc.Support
import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 13
Title "原点をまたぐ閉区間の像"

Introduction "
第11問の区間の右端を s まで縮めます。`0 ≤ s ≤ r` のとき、[−r, s] を二乗して得られる値は減るでしょうか。像の等号を示すには、範囲の確認に加え、範囲内の各 y に届く入力を区間の中で見つける必要があります。
"

/-- 原点をまたぐ閉区間の像。 -/
Statement (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r) : TextII.squareMap '' Set.Icc (-r) s = Set.Icc 0 (r ^ 2) := by
  Hint "集合の外延性で、任意の出力 y について左右の所属条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext y`"
  ext y
  Hint "像と二つの閉区間の所属条件を展開します。"
  Hint (hidden := true) "入力例　`simp only [Set.mem_image, Set.mem_Icc, TextII.squareMap]`"
  simp only [Set.mem_image, Set.mem_Icc, TextII.squareMap]
  Hint "同値の二方向を分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "左から右：像への所属を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "入力 x と上下の境界、出力の等号を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨x, ⟨hl, hu⟩, heq⟩`"
  rcases h with ⟨x, ⟨hl, hu⟩, heq⟩
  Hint (strict := true) "右端 {s} は {r} 以下です。{x} の上界を {r} にそろえましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hur : {x} ≤ {r} := by linarith`"
  have hur : x ≤ r := by linarith
  Hint (strict := true) "第9問の同値のどちらの向きで、入力の範囲から二乗の上界を得られますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hb : {x} ^ 2 ≤ {r} ^ 2 := (TextII.sqLeBound {x} {r} {hr}).mpr ⟨{hl}, {hur}⟩`"
  have hb : x ^ 2 ≤ r ^ 2 := (TextII.sqLeBound x r hr).mpr ⟨hl, hur⟩
  Hint (strict := true) "上界と合わせるため、実数の二乗に共通する下界を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : 0 ≤ {x} ^ 2 := sq_nonneg {x}`"
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  Hint "{y} の下界と上界を証明します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "{y} は平方なので非負です。"
  Hint (hidden := true) "入力例　`nlinarith only [{hn}, {heq}]`"
  nlinarith only [hn, heq]
  Hint "平方の上界と等号から {y} の上界を得ます。"
  Hint (hidden := true) "入力例　`nlinarith only [{hb}, {heq}]`"
  nlinarith only [hb, heq]
  Hint "右から左：{y} が閉区間に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "{y} の非負性と上界を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hy0, hyr⟩`"
  rcases h with ⟨hy0, hyr⟩
  Hint "二乗して {y} になり、右端 {s} が 0 の場合にも区間内に残るのはどの入力でしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨-Real.sqrt {y}, ?_, ?_⟩`"
  refine ⟨-Real.sqrt y, ?_, ?_⟩
  Hint (strict := true) "選んだ入力の上端を調べます。符号を反転する前の平方根にはどんな下界がありますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hroot : 0 ≤ Real.sqrt {y} := Real.sqrt_nonneg {y}`"
  have hroot : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  Hint (strict := true) "{y} が非負なので平方根の二乗は {y} です。"
  Hint (hidden := true) (strict := true) "入力例　`have hsq : (Real.sqrt {y}) ^ 2 = {y} := Real.sq_sqrt {hy0}`"
  have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy0
  Hint (strict := true) "符号を反転しても二乗は変わりません。選んだ入力の二乗が半径の二乗以下だと示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hb : (-Real.sqrt {y}) ^ 2 ≤ {r} ^ 2 := by nlinarith only [{hsq}, {hyr}]`"
  have hb : (-Real.sqrt y) ^ 2 ≤ r ^ 2 := by nlinarith only [hsq, hyr]
  Hint (strict := true) "第9問を使い、今度は平方の上界から選んだ入力の範囲を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hx := (TextII.sqLeBound (-Real.sqrt {y}) {r} {hr}).mp {hb}`"
  have hx := (TextII.sqLeBound (-Real.sqrt y) r hr).mp hb
  Hint "入力が区間に入るための二条件のうち、左端の条件を {hx} から取り出しましょう。"
  Hint (hidden := true) "入力例　`refine ⟨{hx}.1, ?_⟩`"
  refine ⟨hx.1, ?_⟩
  Hint "負の平方根は 0 以下で、{s} は非負です。"
  Hint (hidden := true) "入力例　`linarith only [{hroot}, {hs}]`"
  linarith only [hroot, hs]
  Hint "選んだ入力の二乗を計算します。非負性 {hy0} を使うと、平方根の二乗は何に戻りますか。"
  Hint (hidden := true) "入力例　`nlinarith only [Real.sq_sqrt {hy0}]`"
  nlinarith only [Real.sq_sqrt hy0]

NewTheorem TextII.squarePreimageRay Set.mem_Icc

Conclusion "
### 証明を振り返る
区間内の x は −r ≤ x ≤ r を満たすので 0 ≤ x² ≤ r² です。逆に 0 ≤ y ≤ r² なら −√y は −r 以上 0 以下で、右端 s を越えません。二乗すると y です。証人が左端を越えないことを示すとき、第9問の順方向を通じて排中律を使いました。
"
