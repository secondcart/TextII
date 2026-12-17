# 第15回　像と逆像

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全38問。集合演算と像・逆像の関係を調べ、等号の条件を見つけることが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World15Supplement.lean)

## 第1問　像の所属条件

第13回で学んだ `Set.image` を f に続く二つのシングルクォーテーションで表します。出力 y が像に属するとは、S 内の入力が y を与えることです。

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

像への所属は「元の集合に原像がある」という存在命題です。逆像への所属なら、与えられた入力で関数を評価します。

入力 x が S に属するなら、出力 f x は S の像に属します。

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

逆像 f ⁻¹' T は T に到達するすべての入力を集めた集合です。逆写像の存在は不要です。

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

像への所属は「元の集合に原像がある」という存在命題です。逆像への所属なら、与えられた入力で関数を評価します。

像の場合と違い、存在命題の証人を選ぶ必要はありません。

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

前回の両側の逆写像の条件を使います。逆像そのものは全単射性なしに定義できますが、逆写像があればその像と一致します。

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
  apply Set.ext
  intro x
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

## 第6問　準備：非負の二数の積

平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

平方の大小を示す際、差を積に分解して符号を調べます。

```lean
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの因子がともに非負なら積も非負です。平方の差を因数分解した後は、各因子の符号から不等式を示せます。

### Lean での証明

```lean
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  exact mul_nonneg ha hb
```

</details>

## 第7問　準備：平方の上界から下側の境界

平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

r が非負のとき、平方の上界から x が -r より小さくないことを示します。

```lean
example (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : -r ≤ x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x が −r より小さいと、−x は非負の r より大きくなり、x² > r² です。したがって平方の上限から x の下側にも境界が生まれます。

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

## 第8問　準備：平方の上界から上側の境界

平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

前問と対になる上側の境界の証明です。

```lean
example (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : x ≤ r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
r が非負で x > r なら、平方しても大小が保たれます。これは x² ≤ r² と両立しないため、x ≤ r が必要です。

### Lean での証明

```lean
example (x r : ℝ) (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : x ≤ r := by
  by_contra hn
  have hlt : r < x := lt_of_not_ge hn
  have h1 : 0 < x - r := by linarith
  have h2 : 0 < x + r := by linarith
  have hp : 0 < (x - r) * (x + r) := mul_pos h1 h2
  nlinarith only [h, hp]
```

</details>

## 第9問　平方の上界と区間の同値

平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

このゲームの補助定理 `sqLeBound` を、二つの境界を別々に示した後にまとめます。

```lean
example (x r : ℝ) (hr : 0 ≤ r) : x ^ 2 ≤ r ^ 2 ↔ -r ≤ x ∧ x ≤ r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
r ≥ 0 のとき、x² ≤ r² は原点からの距離が r 以下という条件です。上下の境界を同時に満たす閉区間になります。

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

平方が r² 以上なら、入力は -r 以下か r 以上です。積の符号に帰着する点は前問と同じです。

```lean
example (x r : ℝ) (hr : 0 ≤ r) : r ^ 2 ≤ x ^ 2 ↔ x ≤ -r ∨ r ≤ x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x² ≥ r² は、非負の r について原点からの距離が r 以上という条件です。左側と右側の二つの範囲のどちらかに入れば十分です。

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

## 第11問　準備：半径2の上界

平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

平方写像の例で使う具体的な補助定理を準備します。

```lean
example (x : ℝ) : x ^ 2 ≤ 4 ↔ -2 ≤ x ∧ x ≤ 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
4 = 2² なので、平方が 4 以下になる範囲は −2 から 2 までです。等号が許されるため両端も入ります。

### Lean での証明

```lean
example (x : ℝ) : x ^ 2 ≤ 4 ↔ -2 ≤ x ∧ x ≤ 2 := by
  have h := TextII.sqLeBound x 2 (by norm_num)
  norm_num at h
  exact h
```

</details>

## 第12問　準備：半径1の下界

平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

平方が1以上となる範囲を準備します。

```lean
example (x : ℝ) : 1 ≤ x ^ 2 ↔ x ≤ -1 ∨ 1 ≤ x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
平方が 1 以上なら x は −1 以下または 1 以上です。平方が小さすぎる開区間の内側だけが除かれます。

### Lean での証明

```lean
example (x : ℝ) : 1 ≤ x ^ 2 ↔ x ≤ -1 ∨ 1 ≤ x := by
  have h := TextII.boundLeSq x 1 (by norm_num)
  have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hone] at h
  exact h
```

</details>

## 第13問　区間の像：負の平方根を選ぶ一般形

平方写像の例と区間の問題で同じ証明を使えるよう、0 ≤ s ≤ r の閉区間 [-r,s] の像を求めます。正の平方根は s を超える場合があるので、負の平方根を選びます。

```lean
example (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r) : TextII.squareMap '' Set.Icc (-r) s = Set.Icc 0 (r ^ 2) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
区間の負の側は −r まで延びています。0 ≤ y ≤ r² なら −√y が必ず区間内にあるので、正の側が短くてもすべての y を実現できます。

### Lean での証明

```lean
example (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r) : TextII.squareMap '' Set.Icc (-r) s = Set.Icc 0 (r ^ 2) := by
  apply Set.ext
  intro y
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
  have hroot : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy0
  have hb : (-Real.sqrt y) ^ 2 ≤ r ^ 2 := by nlinarith only [hsq, hyr]
  have hx := (TextII.sqLeBound (-Real.sqrt y) r hr).mp hb
  refine ⟨-Real.sqrt y, ⟨hx.1, ?_⟩, ?_⟩
  linarith only [hroot, hs]
  nlinarith only [hsq]
```

</details>

## 第14問　区間 [-2,1] の像

平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

平方写像の例の像を、前問の負の平方根を用いた一般定理から求めます。

```lean
example : TextII.squareMap '' Set.Icc (-2 : ℝ) 1 = Set.Icc 0 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
区間内で絶対値は 2 以下なので平方は 0 以上 4 以下です。逆に 0 ≤ y ≤ 4 に対して −√y は −2 以上 0 以下で、その平方は y です。よって像は [0,4] です。

### Lean での証明

```lean
example : TextII.squareMap '' Set.Icc (-2 : ℝ) 1 = Set.Icc 0 4 := by
  have h := TextII.squareImageInterval 2 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h
```

</details>

## 第15問　区間 [1,4] の逆像

平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

像と異なり新しい入力を選ばず、固定した入力の所属条件を変形します。

```lean
example : TextII.squareMap ⁻¹' Set.Icc (1 : ℝ) 4 = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
条件は 1 ≤ x² ≤ 4 です。上の制約は −2 ≤ x ≤ 2、下の制約は x ≤ −1 または 1 ≤ x に相当します。両方を満たすのは [−2,−1] と [1,2] の和集合です。

### Lean での証明

```lean
example : TextII.squareMap ⁻¹' Set.Icc (1 : ℝ) 4 = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2 := by
  apply Set.ext
  intro x
  simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_union, TextII.squareMap]
  rw [TextII.oneLeSq x, TextII.sqLeTwo x]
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

平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

どの実数も負の平方を持たないので、負の区間に到達する入力は存在しません。

```lean
example : TextII.squareMap ⁻¹' Set.Icc (-4 : ℝ) (-1) = ∅ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
平方は負になりません。−4 以上 −1 以下の数を出力する実数は存在しないので、この空でない区間の逆像は空集合です。

### Lean での証明

```lean
example : TextII.squareMap ⁻¹' Set.Icc (-4 : ℝ) (-1) = ∅ := by
  apply Set.ext
  intro x
  change (-4 ≤ x ^ 2 ∧ x ^ 2 ≤ -1) ↔ False
  constructor
  intro h
  linarith [h.2, sq_nonneg x]
  intro h
  exact False.elim h
```

</details>

## 第17問　一点集合の逆像は二点になる

平方の上界は原点からの距離の上限です。平方の下界を考えるときは、負の側の区間も残ることに注意してください。

平方写像は全単射ではありませんが、一点集合の逆像は求められます。

```lean
example : TextII.squareMap ⁻¹' ({4} : Set ℝ) = ({-2, 2} : Set ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x² = 4 の解は −2 と 2 です。出力が一点に限られていても、単射でない写像の逆像には複数の点が入り得ます。

### Lean での証明

```lean
example : TextII.squareMap ⁻¹' ({4} : Set ℝ) = ({-2, 2} : Set ℝ) := by
  apply Set.ext
  intro x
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

## 第18問　和集合の逆像

逆像では同じ入力 x を追えます。像では同じ y を生む入力が一つとは限りません。二つの証人を同一視できる条件を探します。

逆像では入力が最初から固定されています。単射性も全射性も仮定しません。

```lean
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∪ D) = (f ⁻¹' C) ∪ (f ⁻¹' D) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x が和集合の逆像に入るとは、f(x) が二集合の少なくとも一方に入ることです。これは x が一方の逆像に入ることと同値です。任意の x で所属条件が一致します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∪ D) = (f ⁻¹' C) ∪ (f ⁻¹' D) := by
  apply Set.ext
  intro x
  rfl
```

</details>

## 第19問　共通部分の逆像

共通部分に入るかどうかを、x を写した先で調べます。`f x` が C と D の両方に入るという条件を、二つの逆像を使って書き直してください。

```lean
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∩ D) = (f ⁻¹' C) ∩ (f ⁻¹' D) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x が共通部分の逆像に入るのは、f(x) が C にも D にも入るときである。これは x が C の逆像にも D の逆像にも入ることと同値なので、両辺の集合は等しい。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C ∩ D) = (f ⁻¹' C) ∩ (f ⁻¹' D) := by
  apply Set.ext
  intro x
  rfl
```

</details>

## 第20問　補集合の逆像

逆像では同じ入力 x を追えます。像では同じ y を生む入力が一つとは限りません。二つの証人を同一視できる条件を探します。

左辺の補集合は終域、右辺の補集合は定義域を全体集合とします。

```lean
example {α β : Type*} (f : α → β) (C : Set β) : f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x が補集合の逆像に属することは f(x) が元の集合に属さないことです。これは x がその逆像に属さないことと同値です。補集合を取る操作と逆像を取る操作を交換できます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (C : Set β) : f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ := by
  apply Set.ext
  intro x
  rfl
```

</details>

## 第21問　補足：差集合の逆像

逆像では同じ入力 x を追えます。像では同じ y を生む入力が一つとは限りません。二つの証人を同一視できる条件を探します。

差集合についても逆像は等号を保ちます。

```lean
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C \ D) = (f ⁻¹' C) \ (f ⁻¹' D) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
出力が差集合に入るとは、一方に属し、他方には属さないことです。同じ入力でこの二条件を判定できるので、逆像は差集合を保ちます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (C D : Set β) : f ⁻¹' (C \ D) = (f ⁻¹' C) \ (f ⁻¹' D) := by
  apply Set.ext
  intro x
  rfl
```

</details>

## 第22問　像と和集合

像の場合は存在量化と選言を組み替えます。逆像の場合と違い、定義を展開するだけでは終わりません。

```lean
example {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∪ T) = f '' S ∪ f '' T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
和集合の元を一つ選ぶと、少なくとも片方の集合の元です。逆にどちらの集合から得た出力にも、和集合の中に同じ証人がいます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∪ T) = f '' S ∪ f '' T := by
  apply Set.ext
  intro y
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

逆像では同じ入力 x を追えます。像では同じ y を生む入力が一つとは限りません。二つの証人を同一視できる条件を探します。

共通部分から出発すると、一つの入力が両方の集合に属します。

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

逆像では同じ入力 x を追えます。像では同じ y を生む入力が一つとは限りません。二つの証人を同一視できる条件を探します。

逆向きの包含では別々の入力が現れます。単射性により同じ入力だと示せます。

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

## 第25問　反例の準備：-1 の像に 1 が属する

1 と −1 は異なるのに平方は一致します。像を取るときにどの情報が失われるか、この二つの入力で調べましょう。

共通部分の像の反例を作るための最初の所属証明です。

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

## 第26問　反例の準備：1 の像に 1 が属する

1 と −1 は異なるのに平方は一致します。像を取るときにどの情報が失われるか、この二つの入力で調べましょう。

共通部分の像の反例を作るための二番目の所属証明です。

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

1 と −1 は異なるのに平方は一致します。像を取るときにどの情報が失われるか、この二つの入力で調べましょう。

平方写像で二つの異なる一点集合を考えます。右辺にだけ現れる具体的な値 1 を使います。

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

1 と −1 は異なるのに平方は一致します。像を取るときにどの情報が失われるか、この二つの入力で調べましょう。

像を取って逆像を取ると、元の入力は必ず含まれます。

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

## 第29問　等号が成立しない例

平方写像で S を 1 だけの一点集合とします。1 と -1 は同じ値を取るため、像の逆像には -1 も含まれます。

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

1 と −1 は異なるのに平方は一致します。像を取るときにどの情報が失われるか、この二つの入力で調べましょう。

単射の場合は余計な入力が追加されません。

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

像と逆像の包含の解答にある逆方向です。すべての部分集合について等号が成立するという仮定を、一点集合に適用します。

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

## 第32問　逆像の像からの包含

T のうち実際に写像が届く値はどれでしょうか。逆像に戻ってもう一度写すと、原像をもつ元だけが残ります。

像と逆像の包含とは操作の順序が反対です。今度は終域の部分集合から始めます。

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

T のうち実際に写像が届く値はどれでしょうか。逆像に戻ってもう一度写すと、原像をもつ元だけが残ります。

平方の非負性から下側の条件は自動的に成立します。

```lean
example : TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
平方は非負なので下側の制約 −1 ≤ x² は自動的です。残る x² ≤ 1 は −1 ≤ x ≤ 1 と同値です。よって逆像は閉区間 [−1,1] そのものです。

### Lean での証明

```lean
example : TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
  apply Set.ext
  intro x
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

T のうち実際に写像が届く値はどれでしょうか。逆像に戻ってもう一度写すと、原像をもつ元だけが残ります。

平方写像の例で負の平方根を選んだ証明を再利用します。

```lean
example : TextII.squareMap '' Set.Icc (-1 : ℝ) 1 = Set.Icc 0 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
−1 以上 1 以下の数を二乗すると値は 0 以上 1 以下です。逆に [0,1] の任意の数 y に対して √y が元の区間に入るので、像は [0,1] です。

### Lean での証明

```lean
example : TextII.squareMap '' Set.Icc (-1 : ℝ) 1 = Set.Icc 0 1 := by
  have h := TextII.squareImageInterval 1 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h
```

</details>

## 第35問　逆像の像の反例

逆像は [-1,1] ですが、その像は [0,1] です。元の区間にある負の値が失われます。

```lean
example : TextII.squareMap '' (TextII.squareMap ⁻¹' Set.Icc (-1 : ℝ) 1) ≠ Set.Icc (-1 : ℝ) 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
[−1,1] の逆像は [−1,1] で、それを再度写すと [0,1] になります。−1 は最初の区間の元ですが、平方写像の値にはなりません。したがって元の集合には戻りません。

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

T のうち実際に写像が届く値はどれでしょうか。逆像に戻ってもう一度写すと、原像をもつ元だけが残ります。

全射なら終域に到達できない元がないので、逆像の像で元の集合に戻れます。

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

## 第37問　補足：逆像の像は値域との共通部分

T のうち実際に写像が届く値はどれでしょうか。逆像に戻ってもう一度写すと、原像をもつ元だけが残ります。

逆像を取ってから像を取ると、T のうち実際に値として現れる元だけが残ります。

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
  apply Set.ext
  intro y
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

## 第38問　総仕上げ：全単射なら二つの操作で元に戻る

T のうち実際に写像が届く値はどれでしょうか。逆像に戻ってもう一度写すと、原像をもつ元だけが残ります。

これまでに証明した二つの一般定理を全単射に適用します。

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

</details>
