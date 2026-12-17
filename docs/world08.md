# 第8回　集合族と添字

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全27問。添字付きの和と共通部分を存在と全称で読み分けることが目標です。各問の解答は必要なときだけ開いてください。

## 第1問　集合族：実数を添字とする一点集合

集合族は添字 i に集合 A i を対応させる関数です。`singletonFamily t` は実数 t だけを含みます。添字と元の型は一般には異なります。

```lean
example : (2 : ℝ) ∈ TextII.singletonFamily 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
添字 t のところに t だけを含む集合を対応させました。この族では 2 は添字としても元としても現れますが、一般の集合族では両者の型が違っても構いません。

### Lean での証明

```lean
example : (2 : ℝ) ∈ TextII.singletonFamily 2 := by
  change (2 : ℝ) ∈ ({2} : Set ℝ)
  exact Set.mem_singleton_iff.mpr rfl
```

</details>

## 第2問　添字付き和集合の所属条件

`A : ι → Set α` は添字の型 ι から集合への関数です。x は α の元、i は ι の元です。和集合への所属は、少なくとも一つの添字が存在することです。

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) : x ∈ (⋃ i, A i) ↔ ∃ i, x ∈ A i := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
和集合への所属を示す証拠は、添字一つと、その添字の集合に入るという証明です。二つの集合で使った「または」が、任意個では「ある添字で」に変わります。

### Lean での証明

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) : x ∈ (⋃ i, A i) ↔ ∃ i, x ∈ A i := by
  exact Set.mem_iUnion
```

</details>

## 第3問　添字付き共通部分の所属条件

共通部分の元はすべての添字に対応する集合に属します。二項の連言を全称量化へ一般化したものです。

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) : x ∈ (⋂ i, A i) ↔ ∀ i, x ∈ A i := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
共通部分の所属条件は、添字をどれに変えても同じ元が入っていることです。添字を一つ指定するたびに、その集合への所属の証明を得られます。

### Lean での証明

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) : x ∈ (⋂ i, A i) ↔ ∀ i, x ∈ A i := by
  exact Set.mem_iInter
```

</details>

## 第4問　和集合への所属：添字を選ぶ

既に x ∈ A j が分かっています。存在量化の証人として j を使いましょう。

ここで示すのは `x ∈ ⋃ i, A i` です。

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hj : x ∈ A j) : x ∈ (⋃ i, A i) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
和集合に入るためには、少なくとも一つの添字についてその集合に入ればよい。すでに x が A(j) に属するので、存在を示す添字として j を使える。

### Lean での証明

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hj : x ∈ A j) : x ∈ (⋃ i, A i) := by
  rw [Set.mem_iUnion]
  exact ⟨j, hj⟩
```

</details>

## 第5問　和集合の所属から添字を取り出す

和集合への所属が仮定にあります。`rw` を仮定に適用する練習です。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) (hx : x ∈ (⋃ i, A i)) : ∃ j : ι, x ∈ A j := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x が和集合に入っていると分かれば、x を含む集合の添字を少なくとも一つ取り出せます。すべての添字が使えるという保証まではありません。

### Lean での証明

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) (hx : x ∈ (⋃ i, A i)) : ∃ j : ι, x ∈ A j := by
  rw [Set.mem_iUnion] at hx
  rcases hx with ⟨j, hj⟩
  exact ⟨j, hj⟩
```

</details>

## 第6問　共通部分への所属：任意の添字

一つの添字だけでは足りません。任意の添字に対する所属条件を示します。

ここで示すのは `x ∈ ⋂ i, A i` です。

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) (h : ∀ i, x ∈ A i) : x ∈ (⋂ i, A i) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
任意に指定された添字での所属が示せるので、全称命題が成立します。これが共通部分への所属に必要な条件のすべてです。

### Lean での証明

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) (h : ∀ i, x ∈ A i) : x ∈ (⋂ i, A i) := by
  rw [Set.mem_iInter]
  intro i
  exact h i
```

</details>

## 第7問　共通部分の所属を特定の添字に適用する

すべての集合に属しているので、指定された j に対応する集合にも属します。

ここで示すのは `x ∈ A j` です。

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hx : x ∈ (⋂ i, A i)) : x ∈ A j := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x が集合族の共通部分に属するということは、どの添字 i に対しても x が A(i) に入るということである。そこで i に j を代入するだけで求める所属が従う。

### Lean での証明

```lean
example {α ι : Type*} (A : ι → Set α) (x : α) (j : ι) (hx : x ∈ (⋂ i, A i)) : x ∈ A j := by
  rw [Set.mem_iInter] at hx
  exact hx j
```

</details>

## 第8問　各集合は和集合に含まれる

包含の定義から、A j の任意の元が和集合に属することを示します。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。

```lean
example {α ι : Type*} (A : ι → Set α) (j : ι) : A j ⊆ (⋃ i, A i) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
A(j) の任意の元 x を取る。x を含む集合がこの族の中に一つあることは、A(j) 自身を挙げれば分かる。したがって x は族の和集合に属し、求める包含が従う。

### Lean での証明

```lean
example {α ι : Type*} (A : ι → Set α) (j : ι) : A j ⊆ (⋃ i, A i) := by
  intro x hx
  rw [Set.mem_iUnion]
  exact ⟨j, hx⟩
```

</details>

## 第9問　共通部分は各集合に含まれる

前問とは逆向きの包含です。共通部分の任意の元を取ります。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。

```lean
example {α ι : Type*} (A : ι → Set α) (j : ι) : (⋂ i, A i) ⊆ A j := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一つの添字 j があるとき、共通部分の元は特に j 番目の集合にも入ります。逆向きの包含は、ほかの集合がその元を含まない場合に失敗します。

### Lean での証明

```lean
example {α ι : Type*} (A : ι → Set α) (j : ι) : (⋂ i, A i) ⊆ A j := by
  intro x hx
  rw [Set.mem_iInter] at hx
  exact hx j
```

</details>

## 第10問　空の添字型：和集合は空集合

`[IsEmpty ι]` は添字が存在しないことを表します。`IsEmpty.false i` は仮に添字 i があれば矛盾を導きます。空の和集合には所属の証人がありません。

```lean
example {α ι : Type*} [IsEmpty ι] (A : ι → Set α) : (⋃ i, A i) = ∅ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
仮に和集合に元 x があれば、x を含む集合の添字 i が存在するはずです。ところが添字の型は空なので、そのような i はありません。したがって和集合には元がなく、空集合に等しくなります。

### Lean での証明

```lean
example {α ι : Type*} [IsEmpty ι] (A : ι → Set α) : (⋃ i, A i) = ∅ := by
  ext x
  rw [Set.mem_iUnion]
  change (∃ i, x ∈ A i) ↔ False
  constructor
  intro h
  rcases h with ⟨i, hi⟩
  exact IsEmpty.false i
  intro hf
  exact False.elim hf
```

</details>

## 第11問　空の添字型：共通部分は全体集合

空の共通部分は空集合ではなく型全体です。満たすべき所属条件が一つもないため、任意の元が属します。

```lean
example {α ι : Type*} [IsEmpty ι] (A : ι → Set α) : (⋂ i, A i) = Set.univ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の x について、共通部分への所属を否定するには、x を含まない集合の添字を一つ示す必要があります。添字が一つもないので、そのような反例は存在しません。どの x も条件を満たし、共通部分は全体集合です。

### Lean での証明

```lean
example {α ι : Type*} [IsEmpty ι] (A : ι → Set α) : (⋂ i, A i) = Set.univ := by
  ext x
  rw [Set.mem_iInter]
  change (∀ i, x ∈ A i) ↔ True
  constructor
  intro h
  exact True.intro
  intro h
  intro i
  exact False.elim (IsEmpty.false i)
```

</details>

## 第12問　全体集合 U を明示した空の和集合

`relUnion U A` は U に属し、かつある添字の集合に属する元を集めます。全体集合を定義の中に保持します。

```lean
example {α ι : Type*} [IsEmpty ι] (U : Set α) (A : ι → Set α) : TextII.relUnion U A = ∅ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
U に属する元があっても、その元を含む集合の添字がありません。二つの条件のうち存在条件が常に偽なので、相対的な和集合も空です。

### Lean での証明

```lean
example {α ι : Type*} [IsEmpty ι] (U : Set α) (A : ι → Set α) : TextII.relUnion U A = ∅ := by
  ext x
  change (x ∈ U ∧ ∃ i, x ∈ A i) ↔ False
  constructor
  intro h
  rcases h with ⟨hu, i, hi⟩
  exact IsEmpty.false i
  intro hf
  exact False.elim hf
```

</details>

## 第13問　全体集合 U を明示した空の共通部分

`relInter U A` は U への所属と、すべての添字への所属を要求します。添字が空の場合にも U への条件は消えません。

```lean
example {α ι : Type*} [IsEmpty ι] (U : Set α) (A : ι → Set α) : TextII.relInter U A = U := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
U への所属は必要ですが、それ以上の条件を課す添字は一つもありません。したがって U の元がすべて残り、相対的な共通部分は U です。

### Lean での証明

```lean
example {α ι : Type*} [IsEmpty ι] (U : Set α) (A : ι → Set α) : TextII.relInter U A = U := by
  ext x
  change (x ∈ U ∧ ∀ i, x ∈ A i) ↔ x ∈ U
  constructor
  intro h
  exact h.1
  intro hu
  refine ⟨hu, ?_⟩
  intro i
  exact False.elim (IsEmpty.false i)
```

</details>

## 第14問　Archimedes性：実数より大きい自然数

実数 x より大きな自然数が存在します。今回はArchimedes性を既知として使い、証明は実数論に譲ります。(n : ℝ) は自然数を実数へ型変換したものです。

```lean
example (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どの実数 x を上界の候補に選んでも、それより大きい自然数があります。実数の中で自然数全体には上界がないというのが、ここで使ったアルキメデス性です。

### Lean での証明

```lean
example (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) := by
  exact exists_nat_gt x
```

</details>

## 第15問　正の自然数に関するArchimedes性

自然数は1から始まります。`PositiveIndex` は第4ワールドの `PosNat` と同じ部分型です。`exists_nat_gt` から得た自然数 k を k+1 にして正性を保証します。

```lean
example (x : ℝ) : ∃ n : TextII.PositiveIndex, x < (n.val : ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x を超える自然数 k を取ると k+1 も x を超え、必ず正です。最初に得た k が 0 である場合も、この一工夫で正の添字を作れます。

### Lean での証明

```lean
example (x : ℝ) : ∃ n : TextII.PositiveIndex, x < (n.val : ℝ) := by
  rcases exists_nat_gt x with ⟨k, hk⟩
  have hpos : 0 < k + 1 := Nat.zero_lt_succ k
  refine ⟨⟨k + 1, hpos⟩, ?_⟩
  change x < ((k + 1 : ℕ) : ℝ)
  rw [Nat.cast_succ]
  linarith
```

</details>

## 第16問　正の添字を実数として扱う

`n.property` は自然数としての `0 < n.val` の証明です。型変換後の正性は `Nat.cast_pos` から得られます。

```lean
example (n : TextII.PositiveIndex) : 0 < (n.val : ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の自然数を実数として読んでも、0 より大きいという関係は保たれます。これで分母を払うときに不等号の向きが変わらないことが保証されます。

### Lean での証明

```lean
example (n : TextII.PositiveIndex) : 0 < (n.val : ℝ) := by
  exact Nat.cast_pos.mpr n.property
```

</details>

## 第17問　半径 1/n は正である

`radius n` は実数としての 1/n です。n は正の自然数なので、分母は0になりません。正の数同士の商は正です。

```lean
example (n : TextII.PositiveIndex) : 0 < TextII.radius n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
分子 1 と分母 n がともに正なので、半径 1/n も正です。このため、半径がいくら小さくなっても、中心 0 は開区間の内部にとどまります。

### Lean での証明

```lean
example (n : TextII.PositiveIndex) : 0 < TextII.radius n := by
  change 0 < 1 / (n.val : ℝ)
  have hn : 0 < (n.val : ℝ) := TextII.indexCastPos n
  apply div_pos
  norm_num
  exact hn
```

</details>

## 第18問　任意の正の実数より小さい 1/n を選ぶ

1/r より大きい正の自然数 n を選びます。正の分母を払うと 1 < n*r になり、これを 1/n < r に戻します。分母の正性を忘れないでください。

```lean
example (r : ℝ) (hr : 0 < r) : ∃ n : TextII.PositiveIndex, TextII.radius n < r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
r > 0 とします。アルキメデス性から 1/r より大きな正の整数 n を取れます。両辺に r を掛けて 1 < nr、さらに n で割って 1/n < r を得ます。

### Lean での証明

```lean
example (r : ℝ) (hr : 0 < r) : ∃ n : TextII.PositiveIndex, TextII.radius n < r := by
  rcases TextII.existsPositiveIndexGt (1 / r) with ⟨n, hn⟩
  have hnpos : 0 < (n.val : ℝ) := TextII.indexCastPos n
  have hmul : 1 < (n.val : ℝ) * r := (div_lt_iff₀ hr).mp hn
  refine ⟨n, ?_⟩
  change 1 / (n.val : ℝ) < r
  apply (div_lt_iff₀ hnpos).mpr
  rw [mul_comm r (n.val : ℝ)]
  exact hmul
```

</details>

## 第19問　原点を中心とする開区間の共通部分

A_n = (-1/n,1/n) の無限個の共通部分は {0} です。x ≠ 0 なら |x| より小さい半径を選べることを使います。逆方向ではすべての半径が正であることを使います。

```lean
example : (⋂ n, TextII.centeredOpen n) = ({0} : Set ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
0 はすべての開区間に入ります。一方、x ≠ 0 なら正の距離 ｜x｜ より小さな半径 1/n が取れます。その区間に x は入らないので、共通部分に残るのは 0 だけです。

### Lean での証明

```lean
example : (⋂ n, TextII.centeredOpen n) = ({0} : Set ℝ) := by
  ext x
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  intro hall
  by_contra hne
  have hp : 0 < |x| := abs_pos.mpr hne
  rcases TextII.existsRadiusLt |x| hp with ⟨n, hn⟩
  have hx := hall n
  rw [TextII.centeredOpen, Set.mem_Ioo] at hx
  have habs : |x| < TextII.radius n := abs_lt.mpr hx
  linarith
  intro hx
  subst x
  intro n
  rw [TextII.centeredOpen, Set.mem_Ioo]
  have hp := TextII.radiusPos n
  constructor
  linarith
  exact hp
```

</details>

## 第20問　正の開区間の共通部分は空

B_n = (0,1/n) はそれぞれ空ではありませんが、共通部分は空です。0 は最初からどの区間にも属しません。正の x に対して x より小さい半径を選ぶと矛盾します。

```lean
example : (⋂ n, TextII.positiveOpen n) = (∅ : Set ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
すべての区間に入る x があれば、まず x > 0 です。そこで 1/n < x となる正の自然数 n を選べます。ところがその区間への所属から x < 1/n となり矛盾します。

### Lean での証明

```lean
example : (⋂ n, TextII.positiveOpen n) = (∅ : Set ℝ) := by
  ext x
  rw [Set.mem_iInter]
  constructor
  intro hall
  rcases TextII.existsPositiveIndexGt 0 with ⟨k, hk⟩
  have h1 := hall k
  change 0 < x ∧ x < TextII.radius k at h1
  rcases TextII.existsRadiusLt x h1.1 with ⟨n, hn⟩
  have hx := hall n
  change 0 < x ∧ x < TextII.radius n at hx
  linarith [hx.2]
  intro hf
  exact False.elim hf
```

</details>

## 第21問　無限個のDe Morgan：和集合の補集合

集合族の De Morgan の法則の第一式を型全体に対する補集合で示します。存在量化の否定は全称量化に変わります。

```lean
example {α ι : Type*} (A : ι → Set α) : (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
和集合に入らない元は、どの添字の集合にも入りません。これはすべての補集合に入るということです。逆にも、どれかの集合に入ればその補集合に入れないので矛盾します。

### Lean での証明

```lean
example {α ι : Type*} (A : ι → Set α) : (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ := by
  ext x
  rw [Set.mem_compl_iff]
  rw [Set.mem_iUnion, Set.mem_iInter]
  constructor
  intro h
  intro i hi
  exact h ⟨i, hi⟩
  intro h hex
  rcases hex with ⟨i, hi⟩
  exact h i hi
```

</details>

## 第22問　無限個のDe Morgan：共通部分の補集合

集合族の De Morgan の法則の第二式。全称量化の否定から反例の存在を得ます。第4ワールドの `TextII.notAll` を再利用します。一般の全称量化の否定から反例を得る方向は古典論理に依存します。

```lean
example {α ι : Type*} (A : ι → Set α) : (⋂ i, A i)ᶜ = ⋃ i, (A i)ᶜ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
共通部分から外れるとは、少なくとも一つ、元を含まない集合があるということです。その添字で補集合に入るので、各補集合の和集合が得られます。

### Lean での証明

```lean
example {α ι : Type*} (A : ι → Set α) : (⋂ i, A i)ᶜ = ⋃ i, (A i)ᶜ := by
  ext x
  rw [Set.mem_compl_iff]
  rw [Set.mem_iInter, Set.mem_iUnion]
  exact TextII.notAll (fun i => x ∈ A i)
```

</details>

## 第23問　全体集合 U に関するDe Morgan：第一式

任意の全体集合 U を明示します。両辺に U への所属を残します。`relUnion` と `relInter` が U への所属を要求するので、各 A i ⊆ U を追加仮定にする必要はありません。

```lean
example {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relUnion U A = TextII.relInter U (fun i => U \ A i) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
U 内で和集合から外れるには、どの添字でも元がその集合に入らないことが必要十分です。U への所属を外側に残すので、添字が空でも両辺は U になります。

### Lean での証明

```lean
example {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relUnion U A = TextII.relInter U (fun i => U \ A i) := by
  ext x
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  refine ⟨hu, ?_⟩
  intro i
  refine ⟨hu, ?_⟩
  intro hi
  exact hn ⟨hu, ⟨i, hi⟩⟩
  intro h
  rcases h with ⟨hu, hall⟩
  refine ⟨hu, ?_⟩
  intro hex
  rcases hex with ⟨_, i, hi⟩
  exact (hall i).2 hi
```

</details>

## 第24問　全体集合 U に関するDe Morgan：第二式

第一式と同様に全体集合 U を保持します。順方向では「すべての A i に属するわけではない」ことから反例の添字を得ます。

```lean
example {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relInter U A = TextII.relUnion U (fun i => U \ A i) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
U に属し、すべての集合に属するわけではないということは、ある添字で U 内の補集合に入るということです。添字が空なら、どちらも空集合になります。

### Lean での証明

```lean
example {α ι : Type*} (U : Set α) (A : ι → Set α) : U \ TextII.relInter U A = TextII.relUnion U (fun i => U \ A i) := by
  ext x
  constructor
  intro h
  rcases h with ⟨hu, hn⟩
  refine ⟨hu, ?_⟩
  have hbad : ¬ (∀ i, x ∈ A i) := fun hall => hn ⟨hu, hall⟩
  rcases (TextII.notAll (fun i => x ∈ A i)).mp hbad with ⟨i, hi⟩
  exact ⟨i, hu, hi⟩
  intro h
  rcases h with ⟨hu, i, _, hi⟩
  refine ⟨hu, ?_⟩
  intro hall
  exact hi (hall.2 i)
```

</details>

## 第25問　閉区間の和集合は実数全体

A_n = [-n,n] の和集合は実数全体です。任意の実数 x を取り、Archimedes性で |x| より大きい正の添字を選びます。

```lean
example : (⋃ n, TextII.closedFamily n) = (Set.univ : Set ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の実数 x に対し、｜x｜ より大きい正の自然数 n が存在します。すると −n ≤ x ≤ n なので、x は第 n 番目の閉区間に属します。したがって和集合は実数全体です。

### Lean での証明

```lean
example : (⋃ n, TextII.closedFamily n) = (Set.univ : Set ℝ) := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  intro h
  exact True.intro
  intro h
  rcases TextII.existsPositiveIndexGt |x| with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  change -(n.val : ℝ) ≤ x ∧ x ≤ (n.val : ℝ)
  have hb := abs_lt.mp hn
  constructor
  exact le_of_lt hb.1
  exact le_of_lt hb.2
```

</details>

## 第26問　半無限区間の共通部分は空

B_n = [n,∞) の共通部分は空です。すべての n に対して n ≤ x が成り立つと仮定し、x より大きな添字を選んで矛盾を導きます。

```lean
example : (⋂ n, TextII.rayFamily n) = (∅ : Set ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
すべての半直線に入る実数 x があるとすれば、すべての正の自然数 n で n ≤ x となります。Archimedes 性により x より大きい n を取れるので矛盾します。

### Lean での証明

```lean
example : (⋂ n, TextII.rayFamily n) = (∅ : Set ℝ) := by
  ext x
  rw [Set.mem_iInter]
  constructor
  intro hall
  rcases TextII.existsPositiveIndexGt x with ⟨n, hn⟩
  have hx := hall n
  change (n.val : ℝ) ≤ x at hx
  linarith
  intro hf
  exact False.elim hf
```

</details>

## 第27問　補充演習：共通部分の定理とDe Morganを再利用する

区間の例前半と集合族の De Morgan の法則の第二式を組み合わせます。左辺を共通部分の補集合に書き換え、その共通部分が {0} であることを使います。

```lean
example : (⋃ n, (TextII.centeredOpen n)ᶜ) = ({0} : Set ℝ)ᶜ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
ある区間の外にあることは、すべての区間に入るわけではないことと同値です。そこで補集合の和を共通部分の補集合に直すと、共通部分が {0} であることから結論が出ます。

### Lean での証明

```lean
example : (⋃ n, (TextII.centeredOpen n)ᶜ) = ({0} : Set ℝ)ᶜ := by
  rw [← TextII.complIInter TextII.centeredOpen]
  rw [TextII.centeredOpenInter]
```

</details>
