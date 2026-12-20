# 第15回　像と逆像

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全38問。`f '' S` は S の元を写して得た出力の集合、`f ⁻¹' T` は T に届く入力の集合です。まずどちらの集合を見ているかを決め、次に、入力を探すのか、一つの入力を固定して調べるのかを考えましょう。

第17・24・31・37問には紙の課題があります。解答例と Lean の模範解答は別々に開けます。[通常の Lean で試す補助教材](../Test/World15Supplement.lean) には、定値写像の反例や、単射・全射を往復で特徴づける証明も収録しました。

## 第1問　像の所属条件

第13回では入力の範囲を制限しました。今度は、出力 y がその範囲から得られるかを考えます。`Set.image f S` は `f '' S` と書きます。二つの引用符の右に置く S は、定義域と終域のどちらの部分集合でしょうか。

```lean
example {α β : Type*} (f : α → β) (S : Set α) (y : β) : y ∈ f '' S ↔ ∃ x ∈ S, f x = y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
像の元 y には、それを生む入力 x が必要です。S への所属と f x = y という等式の両方を満たす x が証人になります。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (S : Set α) (y : β) : y ∈ f '' S ↔ ∃ x ∈ S, f x = y := by
  rfl
```

</details>

## 第2問　像への所属を証明する

第1問の出力 y が最初から `f x` と書かれていて、`x ∈ S` も分かっています。像への所属を示すための入力を、どこから取ればよいでしょうか。

```lean
example {α β : Type*} (f : α → β) (S : Set α) (x : α) (hx : x ∈ S) : f x ∈ f '' S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
f x が S の像に入ることを示すときは、もとの x 自身が証人です。x ∈ S が分かれば、出力の等式は両辺が一致します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (S : Set α) (x : α) (hx : x ∈ S) : f x ∈ f '' S := by
  refine ⟨x, ?_, ?_⟩
  exact hx
  rfl
```

</details>

## 第3問　逆像の所属条件

出力の集合 T を先に決め、そこに届く入力をすべて集めた集合を**逆像**と呼びます。`Set.preimage f T` の記法は `f ⁻¹' T` です。第14回の逆写像が存在しなくても、入力 x を一つ決めれば所属を判定できるのはなぜでしょうか。

```lean
example {α β : Type*} (f : α → β) (T : Set β) (x : α) : x ∈ f ⁻¹' T ↔ f x ∈ T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
逆像には、出力が T に入る入力をすべて集めます。x が与えられているので、所属を調べるために新たな入力を探す必要はありません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (T : Set β) (x : α) : x ∈ f ⁻¹' T ↔ f x ∈ T := by
  rfl
```

</details>

## 第4問　逆像への所属を証明する

第2問では像に入ることを示すために入力を与えました。逆像への所属を示すときも、別の入力を探す必要があるでしょうか。

```lean
example {α β : Type*} (f : α → β) (T : Set β) (x : α) (hx : f x ∈ T) : x ∈ f ⁻¹' T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
f x ∈ T はそのまま x が T の逆像に属する条件です。この判定には f の単射性も全射性も使いません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (T : Set β) (x : α) (hx : f x ∈ T) : x ∈ f ⁻¹' T := by
  exact hx
```

</details>

## 第5問　逆写像による像と逆像

第14回のように g が f の両側の逆写像だとします。T に届く入力を集める方法と、T の元を g で写す方法が同じ集合を与えることを示しましょう。左右の逆の条件をどこで使い分けますか。

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) (T : Set β) : f ⁻¹' T = g '' T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
g が両側の逆写像なら、f x ∈ T から x = g (f x) が得られます。逆に y ∈ T なら f (g y) = y なので、逆像は g による像と一致します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g : β → α) (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) (T : Set β) : f ⁻¹' T = g '' T := by
  ext x
  change f x ∈ T ↔ ∃ y ∈ T, g y = x
  constructor
  intro hx
  refine ⟨f x, hx, ?_⟩
  exact hl x
  intro h
  rcases h with ⟨y, hy, hgy⟩
  rw [← hgy, hr y]
  exact hy
```

</details>

## 第6問　像の包含を逆像の包含に読み替える

S の元を写すと必ず T に入るという条件を、出力の側と入力の側から表してみましょう。第5問のような逆写像がなくても、二つの包含を言い換えられるでしょうか。

```lean
example {α β : Type*} (f : α → β) (S : Set α) (T : Set β) : f '' S ⊆ T ↔ S ⊆ f ⁻¹' T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
左から右へは、`x ∈ S` なら `f x` が S の像に入るので、仮定から `f x ∈ T` です。逆に S が T の逆像に含まれれば、S のどの入力も T に届きます。したがって S の像は T に含まれます。どちらの方向にも逆写像は不要です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (S : Set α) (T : Set β) : f '' S ⊆ T ↔ S ⊆ f ⁻¹' T := by
  constructor
  intro h x hx
  apply h
  exact ⟨x, hx, rfl⟩
  intro h y hy
  rcases hy with ⟨x, hx, heq⟩
  rw [← heq]
  exact h hx
```

</details>

## 第7問　平方の上界から左端を求める

平方写像で r² 以下になる入力は、左へどこまで広がるでしょうか。`0 ≤ r` のもとで、もし x が −r より小さければ、平方の差の符号はどうなるか考えます。`by_contra` で背理法を使います。

```lean
example (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : -r ≤ x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`by_contra` で排中律を使いました。x < −r とすると、−r − x と r − x はともに正です。積を展開すると x² − r² > 0 となり、仮定に矛盾します。よって −r ≤ x です。

### Lean での証明

```lean
example (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : -r ≤ x := by
  by_contra hn
  have hlt : x < -r := lt_of_not_ge hn
  have h1 : 0 < -r - x := by linarith
  have h2 : 0 < r - x := by linarith
  have hp : 0 < (-r - x) * (r - x) := mul_pos h1 h2
  nlinarith only [h, hp]
```

</details>

## 第8問　符号を反転して右端を求める

第7問の左端の結果だけで、右端の条件も引き出せますか。数直線を原点で折り返すと、入力の大小と二乗の値はそれぞれどう変わるでしょうか。

```lean
example (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : x ≤ r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x の代わりに −x を使っても二乗の値は変わりません。第7問の結論 −r ≤ −x を読み替えると x ≤ r です。第7問の背理法を通じて排中律を使っており、新たな場合分けは不要です。

### Lean での証明

```lean
example (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : x ≤ r := by
  have hneg : (-x) ^ 2 ≤ r ^ 2 := by nlinarith only [h]
  have hl := TextII.sqLeLower (-x) r hr hneg
  linarith only [hl]
```

</details>

## 第9問　平方の上界と区間の同値

第7・8問で、平方が r² 以下なら入力は [−r, r] に入ると分かりました。逆向きも成り立つでしょうか。区間の両端からの距離を掛けると、平方の差が現れます。

```lean
example (x r : ℝ) (hr : 0 ≤ r) : x ^ 2 ≤ r ^ 2 ↔ -r ≤ x ∧ x ≤ r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
順方向は第7・8問を通じて排中律を使っています。逆方向では区間の両端からの距離 x + r と r − x がともに非負です。その積 r² − x² も非負なので、x² ≤ r² が従います。

### Lean での証明

```lean
example (x r : ℝ) (hr : 0 ≤ r) : x ^ 2 ≤ r ^ 2 ↔ -r ≤ x ∧ x ≤ r := by
  constructor
  intro h
  constructor
  exact TextII.sqLeLower x r hr h
  exact TextII.sqLeUpper x r hr h
  intro h
  rcases h with ⟨hl, hu⟩
  have h1 : 0 ≤ x + r := by linarith
  have h2 : 0 ≤ r - x := by linarith
  have hp : 0 ≤ (x + r) * (r - x) := mul_nonneg h1 h2
  nlinarith only [hp]
```

</details>

## 第10問　平方の下界と二つの範囲の同値

第9問の不等号を逆にすると、どの点が残るでしょうか。両端も含むことに注意します。順方向では `by_cases` で左の範囲に入るかを分け、残った場合に `by_contra` を使います。

```lean
example (x r : ℝ) (hr : 0 ≤ r) : r ^ 2 ≤ x ^ 2 ↔ x ≤ -r ∨ r ≤ x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
順方向では `by_cases` と `by_contra` で排中律を使います。−r < x < r なら両端からの距離の積 r² − x² は正となり、仮定に反します。逆方向は与えられた選言を分け、どちらの側でも x² − r² が非負になることを示しました。

### Lean での証明

```lean
example (x r : ℝ) (hr : 0 ≤ r) : r ^ 2 ≤ x ^ 2 ↔ x ≤ -r ∨ r ≤ x := by
  constructor
  intro h
  by_cases hl : x ≤ -r
  exact Or.inl hl
  right
  by_contra hu
  have hl' : -r < x := lt_of_not_ge hl
  have hu' : x < r := lt_of_not_ge hu
  have h1 : 0 < x + r := by linarith
  have h2 : 0 < r - x := by linarith
  have hp : 0 < (x + r) * (r - x) := mul_pos h1 h2
  nlinarith only [h, hp]
  intro h
  rcases h with hl | hu
  have h1 : 0 ≤ -r - x := by linarith
  have h2 : 0 ≤ r - x := by linarith
  have hp : 0 ≤ (-r - x) * (r - x) := mul_nonneg h1 h2
  nlinarith only [hp]
  have h1 : 0 ≤ x - r := by linarith
  have h2 : 0 ≤ x + r := by linarith
  have hp : 0 ≤ (x - r) * (x + r) := mul_nonneg h1 h2
  nlinarith only [hp]
```

</details>

## 第11問　原点を中心とする閉区間の像の範囲

[−r, r] のどこから出発しても、二乗した値が [0, r²] に入ることを示します。第6問の同値を使うと、像の入力を探す代わりに、与えられた入力をどう調べられるでしょうか。

```lean
example (r : ℝ) (hr : 0 ≤ r) : TextII.squareMap '' Set.Icc (-r) r ⊆ Set.Icc 0 (r ^ 2) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第6問で包含を入力の条件に直しました。x² は非負で、上界は第9問の逆方向から従います。この向きの計算は排中律なしでできます。これで像の範囲を絞れましたが、区間のすべての点に届くかどうかはまだ別の問題です。

### Lean での証明

```lean
example (r : ℝ) (hr : 0 ≤ r) : TextII.squareMap '' Set.Icc (-r) r ⊆ Set.Icc 0 (r ^ 2) := by
  rw [TextII.imageSubsetIff]
  intro x hx
  change 0 ≤ x ^ 2 ∧ x ^ 2 ≤ r ^ 2
  constructor
  exact sq_nonneg x
  exact (TextII.sqLeBound x r hr).mpr hx
```

</details>

## 第12問　半直線の逆像を二つの範囲に分ける

今度は出力の範囲を半直線 `Set.Ici (r ^ 2)`、つまり [r², ∞) と指定します。その逆像を求めるには、第9・10問のどちらを使いますか。原点の左右に分けて考えましょう。

```lean
example (r : ℝ) (hr : 0 ≤ r) : TextII.squareMap ⁻¹' Set.Ici (r ^ 2) = {x | x ≤ -r} ∪ Set.Ici r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
入力の条件は r² ≤ x² です。第10問の同値で、左の半直線か右の半直線に入ることに直せます。順方向では第10問を通じて排中律を使います。r = 0 でも結論は成り立ち、二つの半直線は原点で重なります。

### Lean での証明

```lean
example (r : ℝ) (hr : 0 ≤ r) : TextII.squareMap ⁻¹' Set.Ici (r ^ 2) = {x | x ≤ -r} ∪ Set.Ici r := by
  ext x
  change r ^ 2 ≤ x ^ 2 ↔ x ≤ -r ∨ r ≤ x
  exact TextII.boundLeSq x r hr
```

</details>

## 第13問　原点をまたぐ閉区間の像

第11問の区間の右端を s まで縮めます。`0 ≤ s ≤ r` のとき、[−r, s] を二乗して得られる値は減るでしょうか。像の等号を示すには、範囲の確認に加え、範囲内の各 y に届く入力を区間の中で見つける必要があります。

```lean
example (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r) : TextII.squareMap '' Set.Icc (-r) s = Set.Icc 0 (r ^ 2) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
区間内の x は −r ≤ x ≤ r を満たすので 0 ≤ x² ≤ r² です。逆に 0 ≤ y ≤ r² なら −√y は −r 以上 0 以下で、右端 s を越えません。二乗すると y です。証人が左端を越えないことを示すとき、第9問の順方向を通じて排中律を使いました。

### Lean での証明

```lean
example (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r) : TextII.squareMap '' Set.Icc (-r) s = Set.Icc 0 (r ^ 2) := by
  ext y
  simp only [Set.mem_image, Set.mem_Icc, TextII.squareMap]
  constructor
  intro h
  rcases h with ⟨x, ⟨hl, hu⟩, heq⟩
  have hur : x ≤ r := by linarith
  have hb : x ^ 2 ≤ r ^ 2 := (TextII.sqLeBound x r hr).mpr ⟨hl, hur⟩
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  constructor
  nlinarith only [hn, heq]
  nlinarith only [hb, heq]
  intro h
  rcases h with ⟨hy0, hyr⟩
  refine ⟨-Real.sqrt y, ?_, ?_⟩
  have hroot : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy0
  have hb : (-Real.sqrt y) ^ 2 ≤ r ^ 2 := by nlinarith only [hsq, hyr]
  have hx := (TextII.sqLeBound (-Real.sqrt y) r hr).mp hb
  refine ⟨hx.1, ?_⟩
  linarith only [hroot, hs]
  nlinarith only [Real.sq_sqrt hy0]
```

</details>

## 第14問　区間 [-2,1] の像

[−2, 1] の左端と右端の二乗を比べましょう。最小値は端点で取るでしょうか。予想を立ててから、第13問の定理を具体的な区間に適用してください。

```lean
example : TextII.squareMap '' Set.Icc (-2 : ℝ) 1 = Set.Icc 0 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
区間内で絶対値は 2 以下なので平方は 0 以上 4 以下です。逆に 0 ≤ y ≤ 4 に対して −√y は −2 以上 0 以下で、その平方は y です。よって像は [0, 4] です。Lean の証明では第13問を通じて排中律を使いました。

### Lean での証明

```lean
example : TextII.squareMap '' Set.Icc (-2 : ℝ) 1 = Set.Icc 0 4 := by
  have h := TextII.squareImageInterval 2 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h
```

</details>

## 第15問　区間 [1,4] の逆像

第14問では入力の区間を指定しました。今度は出力を [1, 4] に指定します。二乗した値についての下限と上限は、それぞれ数直線のどこを残すでしょうか。第9・10問を必要な半径で使います。

```lean
example : TextII.squareMap ⁻¹' Set.Icc (1 : ℝ) 4 = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
条件は 1 ≤ x² ≤ 4 です。第9問を半径 2 で使うと −2 ≤ x ≤ 2、第10問を半径 1 で使うと x ≤ −1 または 1 ≤ x です。両方を満たすのは [−2, −1] と [1, 2] の和集合です。入力の範囲を絞る向きでは両定理を通じて排中律を使いました。

### Lean での証明

```lean
example : TextII.squareMap ⁻¹' Set.Icc (1 : ℝ) 4 = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2 := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_union, TextII.squareMap]
  have lower := TextII.boundLeSq x 1 (by norm_num)
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hone] at lower
  have upper := TextII.sqLeBound x 2 (by norm_num)
  norm_num at upper
  rw [lower, upper]
  constructor
  intro h
  rcases h with ⟨h, hl, hu⟩
  rcases h with hn | hp
  exact Or.inl ⟨hl, hn⟩
  exact Or.inr ⟨hp, hu⟩
  intro h
  rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
  refine ⟨Or.inl hu, hl, ?_⟩
  linarith
  refine ⟨Or.inr hl, ?_, hu⟩
  linarith
```

</details>

## 第16問　負の区間の逆像は空集合

出力を [−4, −1] に指定すると、第15問と同じように二つの区間が残るでしょうか。実数の平方が取り得る値を思い出してください。

```lean
example : TextII.squareMap ⁻¹' Set.Icc (-4 : ℝ) (-1) = ∅ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どの実数の平方も非負なので、−4 以上 −1 以下にはなりません。空でない区間にも逆像が空になるものがあります。ここでは平方の非負性と矛盾からの推論だけで十分で、第9・10問の排中律を使う議論は不要です。

### Lean での証明

```lean
example : TextII.squareMap ⁻¹' Set.Icc (-4 : ℝ) (-1) = ∅ := by
  ext x
  change (-4 ≤ x ^ 2 ∧ x ^ 2 ≤ -1) ↔ False
  constructor
  intro h
  linarith [h.2, sq_nonneg x]
  intro h
  exact False.elim h
```

</details>

## 第17問　一点集合の逆像は二点になる

出力を 4 だけに絞ります。`x ^ 2 = 4` を上からと下からの二つの条件として読むと、第15問の計算で使った境界のうち、どの点だけが残りますか。

```lean
example : TextII.squareMap ⁻¹' ({4} : Set ℝ) = ({-2, 2} : Set ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x² = 4 なら −2 ≤ x ≤ 2 であり、同時に x ≤ −2 または 2 ≤ x です。残る二つの端点はどちらも二乗すると 4 になります。第9問を半径 2 で使った `TextII.sqLeTwo` と、第10問を通じて排中律を使いました。

### Lean での証明

```lean
example : TextII.squareMap ⁻¹' ({4} : Set ℝ) = ({-2, 2} : Set ℝ) := by
  ext x
  change x ^ 2 = 4 ↔ x ∈ ({-2, 2} : Set ℝ)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  intro h
  have h1 : x ^ 2 ≤ 4 := by nlinarith only [h]
  have hb := (TextII.sqLeTwo x).mp h1
  have h2 : (2 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith only [h]
  have hc := (TextII.boundLeSq x 2 (by norm_num)).mp h2
  rcases hc with hn | hp
  left
  linarith only [hb.1, hn]
  right
  linarith only [hb.2, hp]
  intro h
  rcases h with hn | hp
  subst x
  norm_num
  subst x
  norm_num
```

</details>

### 紙で考える課題


実数の平方写像で、`{4}`、[1, 4]、[−4, −1] の逆像をそれぞれ数直線に描きましょう。端点を含むかにも注意してください。各逆像をもう一度写すと、最初の集合に戻りますか。

<details>
<summary>紙の課題の解答例を開く</summary>

最初に、入力 x の二乗が指定された集合に入る範囲を求めます。図の塗りつぶした点は端点を含むことを表します。

![平方写像の逆像を上から順に表示。−2 と 2 の二点、区間 [−2, −1] と [1, 2]、空集合。](world15-preimages.svg)

| 出力の集合 T | 逆像 | 逆像をもう一度写した集合 |
| --- | --- | --- |
| `{4}` | `{−2, 2}` | `{4}` |
| [1, 4] | [−2, −1] ∪ [1, 2] | [1, 4] |
| [−4, −1] | ∅ | ∅ |

1 行目では二つの点が同じ値 4 に戻ります。2 行目では 1 ≤ y ≤ 4 の各 y に対して √y が [1, 2] に入り、−√y も [−2, −1] に入ります。したがって区間の途中も欠けません。3 行目では負の数に届く入力が一つもないので、写し直しても空集合のままです。

</details>

## 第18問　和集合の逆像

ここからは一般の写像を考えます。C と D を合わせてから逆像を取る場合と、別々に逆像を取ってから合わせる場合で、入力 x の所属条件を読み比べてください。

```lean
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∪ D) = (f ⁻¹' C) ∪ (f ⁻¹' D) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x が和集合の逆像に入る条件は、`f x` が C と D の少なくとも一方に入ることです。これは x がどちらかの逆像に入るという条件と一致します。選言をそのまま読み替えるので排中律は不要です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∪ D) = (f ⁻¹' C) ∪ (f ⁻¹' D) := by
  ext x
  rfl
```

</details>

## 第19問　共通部分の逆像

第18問の「少なくとも一方」を「両方」に替えます。二つの条件を確かめるとき、同じ入力 x について調べる出力はいくつあるでしょうか。

```lean
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∩ D) = (f ⁻¹' C) ∩ (f ⁻¹' D) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x が共通部分の逆像に入るのは、`f x` が C にも D にも入るときです。これは x が二つの逆像の両方に入ることと同値です。同じ出力についての連言を読むだけで、排中律は使いません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∩ D) = (f ⁻¹' C) ∩ (f ⁻¹' D) := by
  ext x
  rfl
```

</details>

## 第20問　補集合の逆像

終域で C に入らない値を指定することと、定義域で C の逆像から外れることを比べます。左右の補集合はそれぞれ何を全体集合として取っていますか。

```lean
example {α β : Type*} (f : α → β) (C : Set β) : f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x が補集合の逆像に入る条件は `f x ∉ C` です。これは x が C の逆像に入らないことと同じです。否定をそのまま使うので、所属するかどうかを排中律で場合分けする必要はありません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (C : Set β) : f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ := by
  ext x
  rfl
```

</details>

## 第21問　差集合の逆像

第19問と第20問の考えを合わせます。C から D を取り除いた部分に届くために、出力が満たすべき二条件は何でしょうか。

```lean
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C \ D) = (f ⁻¹' C) \ (f ⁻¹' D) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
両辺の所属条件は `f x ∈ C ∧ f x ∉ D` です。第18〜21問では同じ出力に対する論理式を読み替えただけで、排中律は使いませんでした。像の場合にも、両辺で同じ入力を使えるか考えてみましょう。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C \ D) = (f ⁻¹' C) \ (f ⁻¹' D) := by
  ext x
  rfl
```

</details>

## 第22問　像と和集合

第18問では一つの入力を固定できました。今度は和集合の像です。出力 y を生む入力を一つ取り出せたとき、その入力の所属からどちらの像に y が入るか判断できますか。

```lean
example {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∪ T) = f '' S ∪ f '' T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
和集合の元がどちらに属するか、与えられた選言を分ければ、その入力を対応する像の証人にできます。逆に、片方の像の証人は和集合の像の証人にもなります。新たな真偽の判定はせず、排中律も使いません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∪ T) = f '' S ∪ f '' T := by
  ext y
  constructor
  intro h
  rcases h with ⟨x, hx, heq⟩
  rcases hx with hs | ht
  left
  exact ⟨x, hs, heq⟩
  right
  exact ⟨x, ht, heq⟩
  intro h
  rcases h with ⟨s, hs, heq⟩ | ⟨t, ht, heq⟩
  exact ⟨s, Or.inl hs, heq⟩
  exact ⟨t, Or.inr ht, heq⟩
```

</details>

## 第23問　像と共通部分：常に成立する包含

第22問の和集合を共通部分に替えます。S と T の両方に入る入力から得た出力を、二つの像で別々に説明するには、何個の入力が必要でしょうか。

```lean
example {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∩ T) ⊆ f '' S ∩ f '' T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
共通部分の元から出た値なら、その元を両方の像の証人に使えます。逆向きでは二つの証人が同じとは限らない点が障害です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∩ T) ⊆ f '' S ∩ f '' T := by
  intro y hy
  rcases hy with ⟨x, hx, heq⟩
  constructor
  exact ⟨x, hx.1, heq⟩
  exact ⟨x, hx.2, heq⟩
```

</details>

## 第24問　単射なら共通部分の像で等号

第23問の逆向きでは、同じ y に対して S の中と T の中で別々に入力が見つかります。第14回の単射性があれば、一つの入力にまとめられるのはなぜでしょうか。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの像に共通する値の原像をそれぞれ選ぶと、単射性により同じ入力になります。これで共通部分の中に証人が得られます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  apply Set.Subset.antisymm
  exact TextII.imageInterSubset f S T
  intro y hy
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  have heq : f s = f t := hsy.trans hty.symm
  have hst : s = t := hf heq
  rw [← hst] at ht
  exact ⟨s, ⟨hs, ht⟩, hsy⟩
```

</details>

### 紙で考える課題


平方写像以外で、`f '' (S ∩ T) ≠ f '' S ∩ f '' T` となる例を作りましょう。定義域が `{1, 2}`、終域が `{a}` の写像で試してください。なぜ第19問の逆像では同じ問題が起きないのでしょうか。

<details>
<summary>紙の課題の解答例を開く</summary>

`f(1) = f(2) = a` とし、`S = {1}`、`T = {2}` とします。

- S と T は交わらないので、`f '' (S ∩ T) = ∅` です。
- S からも T からも a に届くので、`f '' S ∩ f '' T = {a}` です。

右辺への所属には、S の中で見つけた入力 1 と T の中で見つけた入力 2 を別々に使えます。左辺に入れるには、同じ入力が両方の集合に入る必要があります。単射なら、出力が一致する二つの入力を一つにまとめられます。

第19問の逆像では、最初に一つの x を固定します。どちらの条件も同じ `f x` について判定するので、異なる証人をそろえる問題がありません。

</details>

## 第25問　負の一点集合の像への所属

単射性を外した場合を平方写像で調べます。まず負の数だけを含む一点集合に注目します。指定された出力を生む入力は、その集合の中にありますか。

```lean
example : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
−1 の平方は 1 です。負の数だけからなる一点集合の像にも、正の数 1 が現れます。

### Lean での証明

```lean
example : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) := by
  refine ⟨-1, ?_, ?_⟩
  rfl
  change (-1 : ℝ) ^ 2 = 1
  norm_num
```

</details>

## 第26問　正の一点集合の像への所属

第25問と同じ出力に、別の一点集合からも届くでしょうか。今度は正の数だけを含む集合で確かめましょう。

```lean
example : (1 : ℝ) ∈ TextII.squareMap '' ({1} : Set ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1 の平方も 1 です。二つの一点集合は交わりませんが、それぞれの像には共通の元 1 ができました。

### Lean での証明

```lean
example : (1 : ℝ) ∈ TextII.squareMap '' ({1} : Set ℝ) := by
  refine ⟨1, ?_, ?_⟩
  rfl
  change (1 : ℝ) ^ 2 = 1
  norm_num
```

</details>

## 第27問　共通部分の像の反例

第25・26問の二つの一点集合は交わるでしょうか。一方、それぞれを写したあとの共通部分にはどんな元が入りますか。片方にしか属さない値を探しましょう。

```lean
example : TextII.squareMap '' (({-1} : Set ℝ) ∩ {1}) ≠ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
−1 と 1 の平方はどちらも 1 なので、二つの一点集合の像には共通の元 1 があります。一方、元の一点集合どうしは交わりません。共通部分の像には 1 が入らず、等式は破れます。

### Lean での証明

```lean
example : TextII.squareMap '' (({-1} : Set ℝ) ∩ {1}) ≠ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ) := by
  intro h
  have hy := And.intro TextII.squareImageMinusOne TextII.squareImageOne
  rw [← Set.mem_inter_iff] at hy
  rw [← h] at hy
  rcases hy with ⟨x, hx, heq⟩
  have h1 : x = -1 := Set.mem_singleton_iff.mp hx.1
  have h2 : x = 1 := Set.mem_singleton_iff.mp hx.2
  linarith
```

</details>

## 第28問　像の逆像への包含

入力の集合 S から出発して、像を取り、その逆像を取ります。最初に S にいた x が、往復の途中で失われることはあるでしょうか。

```lean
example {α β : Type*} (f : α → β) (S : Set α) : S ⊆ f ⁻¹' (f '' S) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
S に属する任意の x について、x 自身を証人にすれば f(x) は S の像に属します。したがって x はその逆像に入ります。この包含に単射性は必要ありません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (S : Set α) : S ⊆ f ⁻¹' (f '' S) := by
  intro x hx
  exact TextII.imageIntro f S x hx
```

</details>

## 第29問　像の逆像に元が増える例

第28問の包含はいつも等号になるでしょうか。平方写像で `{1}` の像の逆像を考えます。1 以外に戻ってくる入力があるか探してください。

```lean
example : TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) ≠ ({1} : Set ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
−1 の平方は 1 の平方に等しいので、−1 は {1} の像の逆像に属します。しかし −1 は {1} の元ではありません。同じ出力をもつ別の入力が戻ってくるため、等式は成り立ちません。

### Lean での証明

```lean
example : TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) ≠ ({1} : Set ℝ) := by
  intro h
  have hx : (-1 : ℝ) ∈ TextII.squareMap ⁻¹' (TextII.squareMap '' ({1} : Set ℝ)) := ⟨1, rfl, TextII.squareEqualValues⟩
  rw [h] at hx
  have hbad : (-1 : ℝ) = 1 := Set.mem_singleton_iff.mp hx
  norm_num at hbad
```

</details>

## 第30問　単射なら像の逆像は元の集合

第29問で余分な元が生じた理由を考えましょう。f が単射なら、S の外の入力に S の中の入力と同じ値を取らせることはできますか。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S : Set α) : f ⁻¹' (f '' S) = S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
S の像に f x が入ると、S の中に x と同じ値を取る元があります。単射ならそれは x 自身なので、逆像を取っても元は増えません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S : Set α) : f ⁻¹' (f '' S) = S := by
  apply Set.Subset.antisymm
  intro x hx
  rcases hx with ⟨s, hs, heq⟩
  have he : s = x := hf heq
  rw [← he]
  exact hs
  exact TextII.subsetPreimageImage f S
```

</details>

## 第31問　すべての像の逆像の等号から単射性

第30問の逆を示します。どの集合でも往復すると元に戻ると仮定します。出力が同じ a と b を比べるには、この仮定をどんな小さな集合に使えばよいでしょうか。

```lean
example {α β : Type*} (f : α → β) (h : ∀ S : Set α, f ⁻¹' (f '' S) = S) : Function.Injective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
同じ値に写る二元の一方で一点集合を作ります。像の逆像には他方も入るので、もとの一点集合に戻るなら二元は一致します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (h : ∀ S : Set α, f ⁻¹' (f '' S) = S) : Function.Injective f := by
  intro a b hab
  have hb : b ∈ f ⁻¹' (f '' ({a} : Set α)) := ⟨a, rfl, hab⟩
  rw [h {a}] at hb
  exact (Set.mem_singleton_iff.mp hb).symm
```

</details>

### 紙で考える課題


第30・31問から、すべての S で `f ⁻¹' (f '' S) = S` が成り立つことと単射性が同値だと説明しましょう。今度はすべての T で `f '' (f ⁻¹' T) = T` が成り立つことと、どの性質が同値でしょうか。両方向の証明を考えてください。

<details>
<summary>紙の課題の解答例を開く</summary>

**入力から出発したとき**

`Function.Injective f ↔ ∀ S, f ⁻¹' (f '' S) = S` です。

- 順方向は第30問です。往復して戻った x は S のある元と同じ値に写るため、単射ならその元自身です。逆向きの包含は第28問で示しました。
- 逆方向は第31問です。`f a = f b` なら b は `{a}` の像の逆像に入ります。仮定より `b ∈ {a}` なので a = b です。

**出力から出発したとき**

`Function.Surjective f ↔ ∀ T, f '' (f ⁻¹' T) = T` です。

- 全射なら、T 内の任意の y に対して `f x = y` となる x が取れます。x は T の逆像に属するので、y は往復後の集合に入ります。逆に、逆像の元を写せば必ず T に入ります。これが第36問の証明です。
- すべての T で等号が成り立つとします。任意の y に対し `T = {y}` と置きます。y は T に属するので逆像の像にも入ります。像への所属を開けば、`f x = y` となる x が見つかり、全射性が従います。

どちらの逆方向でも「すべての集合」という仮定を一点集合に使ったことが鍵です。

</details>

## 第32問　逆像の像からの包含

今度は終域の部分集合 T から出発します。逆像に入った入力をもう一度写したとき、T の外に出ることはあるでしょうか。第28問とは包含の向きがどう変わるかにも注目します。

```lean
example {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
T の逆像の元 x には f(x) ∈ T が成り立ちます。したがって、その逆像の像に属する任意の y は、このような f(x) として T に属します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  intro y hy
  rcases hy with ⟨x, hx, heq⟩
  change f x ∈ T at hx
  rw [heq] at hx
  exact hx
```

</details>

## 第33問　区間 [-1,1] の逆像

平方写像で [−1, 1] から出発し、まず逆像を求めます。二つの端点の条件のうち、平方の非負性だけで満たされるのはどちらでしょうか。

```lean
example : TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
平方は非負なので下側の条件 −1 ≤ x² は自動的に成り立ちます。残る x² ≤ 1 は −1 ≤ x ≤ 1 と同値です。よって逆像は閉区間 [−1, 1] です。第9問で平方の上界から入力の範囲を求める向きに排中律を使っています。

### Lean での証明

```lean
example : TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Icc, TextII.squareMap]
  have hb := TextII.sqLeBound x 1 (by norm_num)
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hone] at hb
  constructor
  intro h
  exact hb.mp h.2
  intro h
  constructor
  linarith [sq_nonneg x]
  exact hb.mpr h
```

</details>

## 第34問　区間 [-1,1] の像

第33問で得た入力の区間を、今度は平方写像で写します。原点から両端までの距離が等しいときにも、第13問の定理を使えるでしょうか。

```lean
example : TextII.squareMap '' Set.Icc (-1 : ℝ) 1 = Set.Icc 0 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
−1 以上 1 以下の数を二乗すると値は 0 以上 1 以下です。逆に [0, 1] の任意の数 y に対して −√y は元の区間に入り、二乗すると y です。第13問で使った排中律に依存しています。

### Lean での証明

```lean
example : TextII.squareMap '' Set.Icc (-1 : ℝ) 1 = Set.Icc 0 1 := by
  have h := TextII.squareImageInterval 1 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h
```

</details>

## 第35問　逆像の像の反例

第33・34問の二つの操作をつなげます。[−1, 1] の逆像を写し直すと、元の区間のどの点が戻ってこないでしょうか。等号を否定できる点を一つ探してください。

```lean
example : TextII.squareMap '' (TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1) ≠ Set.Icc (-1 : ℝ) 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
[−1, 1] の逆像は [−1, 1] で、写し直すと [0, 1] になります。例えば −1 は元の区間に属しますが、平方写像の値にはなりません。第33・34問を使ったこの計算は排中律に依存します。反例を一つ示すだけなら、平方の非負性からも直接示せます。

### Lean での証明

```lean
example : TextII.squareMap '' (TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1) ≠ Set.Icc (-1 : ℝ) 1 := by
  rw [TextII.squarePreimageUnit, TextII.squareImageUnit]
  intro h
  have hx : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [← h] at hx
  linarith only [hx.1]
```

</details>

## 第36問　全射なら逆像の像は元の集合

第35問で元に戻らなかった点にも入力があれば、何が変わるでしょうか。全射性を使って第32問で残した向きの包含を示します。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
T の任意の元には全射性から原像があります。その原像は T の逆像に属するので、再び像を取ったとき T のどの元も失われません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  apply Set.Subset.antisymm
  exact TextII.imagePreimageSubset f T
  intro y hy
  rcases hf y with ⟨x, heq⟩
  refine ⟨x, ?_, heq⟩
  change f x ∈ T
  rw [heq]
  exact hy
```

</details>

## 第37問　逆像の像は値域との共通部分

全射性を仮定しないとき、T のどの部分が戻ってくるでしょうか。第13回の `Set.range f` を使い、元の集合に入る条件と、実際に出力できる条件に分けて考えます。

```lean
example {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) = T ∩ Set.range f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
T の逆像を写し直して得られるのは、T の中で実際に出力として現れる値です。したがって残る部分は T と値域の共通部分です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) = T ∩ Set.range f := by
  ext y
  constructor
  intro h
  rcases h with ⟨x, hx, heq⟩
  constructor
  change f x ∈ T at hx
  rw [← heq]
  exact hx
  exact ⟨x, heq⟩
  intro h
  rcases h with ⟨hy, ⟨x, heq⟩⟩
  refine ⟨x, ?_, heq⟩
  change f x ∈ T
  rw [heq]
  exact hy
```

</details>

### 紙で考える課題


整数を 2 倍する写像 `f : ℤ → ℤ` と `T = {1, 2, 3, 4}` について、T の逆像、その像、T と値域の共通部分をそれぞれ求めましょう。元に戻らない点にはどんな特徴がありますか。

<details>
<summary>紙の課題の解答例を開く</summary>

`2n` が 1, 2, 3, 4 のいずれかになる整数は 1 と 2 だけです。したがって `f ⁻¹' T = {1, 2}` で、それを写し直すと `{2, 4}` です。

値域は偶数全体です。偶数は整数 k を使って 2k と書けるので必ず届き、奇数には届きません。したがって `T ∩ Set.range f = {2, 4}` となり、逆像の像に一致します。T から失われた 1 と 3 は、どちらも値域の外にあります。

</details>

## 第38問　総仕上げ：全単射なら二つの操作で元に戻る

第30問では入力の集合、第36問では出力の集合から出発しました。全単射の二つの性質をどちらの往復に使うと、それぞれの集合を復元できるでしょうか。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Bijective f) (S : Set α) (T : Set β) : f ⁻¹' (f '' S) = S ∧ f '' (f ⁻¹' T) = T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
像を逆像で戻すときは単射性が余分な入力を防ぎ、逆像を像で戻すときは全射性が出力の欠落を防ぎます。全単射なら両方が成立します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hf : Function.Bijective f) (S : Set α) (T : Set β) : f ⁻¹' (f '' S) = S ∧ f '' (f ⁻¹' T) = T := by
  constructor
  exact TextII.preimageImageOfInjective f hf.1 S
  exact TextII.imagePreimageOfSurjective f hf.2 T
```

### 第15回のまとめ

#### 同じ入力を使えるか
逆像は和集合・共通部分・補集合・差集合の四つをすべて保ちます。一つの入力 x について同じ出力 `f x` を調べるからです。像が一般に保つのは、この四つのうち和集合です。共通部分では二つの像の証人が違うことがありますが、単射なら同じ出力を与える入力が一致し、等号が成り立ちます。

#### 入力からの往復と単射
`S ⊆ f ⁻¹' (f '' S)` はいつでも成り立ちます。同じ値に写る別の入力があると、逆像に余分な元が加わります。第30・31問で、どの S も元に戻ることと単射性が同値だと分かりました。

#### 出力からの往復と全射
`f '' (f ⁻¹' T) = T ∩ Set.range f` です。平方写像で [−1, 1] から出発すると、戻るのは [0, 1] だけです。どの T も元に戻るのは全射のとき、かつそのときに限ります。逆向きは、各出力を一点集合にして調べられます。

#### 排中律を使ったところ
第7問は `by_contra`、第10問は `by_cases` と `by_contra` で排中律を使いました。第8・9問は第7問の結果を使い、第12〜15・17・33〜35問の計算にもこれらの結果が関わります。第11問で使う第9問の逆方向は積の非負性だけで示せます。第16問の空集合の計算、第18〜21問の逆像の公式、第22問の和集合の像にも排中律は不要です。

次に学べるのは第26回「整数・有理数・実数の構成」です。

</details>
