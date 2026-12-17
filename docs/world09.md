# 第9回　冪集合と直積

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全29問。部分集合を一つの元として扱い、順序対から直積を調べることが目標です。各問の解答は必要なときだけ開いてください。

## 第1問　冪集合の定義

A の冪集合の元は A の部分集合です。`A : Set α` ならば冪集合の型は `Set (Set α)` です。

```lean
example {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
冪集合の元を一つ選ぶことは、元の集合の部分集合を一つ選ぶことです。ここで B 自身が一つの元になります。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  rfl
```

</details>

## 第2問　空集合は冪集合の元

空集合はどんな集合の部分集合でもあります。冪集合の定義からこの事実を使います。

ここで示すのは `∅ ∈ 𝒫 A` です。

```lean
example {α : Type*} (A : Set α) : (∅ : Set α) ∈ Set.powerset A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
空集合には A の外に出る元が一つもありません。したがって空集合はどの A の部分集合でもあり、冪集合は常に空でない集合です。

### Lean での証明

```lean
example {α : Type*} (A : Set α) : (∅ : Set α) ∈ Set.powerset A := by
  exact Set.empty_subset A
```

</details>

## 第3問　集合自身は冪集合の元

A 自身も A の部分集合です。包含の定義に戻って証明します。

ここで示すのは `A ∈ 𝒫 A` です。

```lean
example {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A のどの元も A に属するので、A ⊆ A です。この包含を冪集合への所属として読むと A ∈ 𝒫(A) が得られます。

### Lean での証明

```lean
example {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  intro x hx
  exact hx
```

</details>

## 第4問　一点集合が冪集合に属する条件

a 一つからなる集合が A の部分集合であることと、a が A に属することは同値です。

途中で `x = a` が分かると、どの条件に使えるでしょうか。

```lean
example {α : Type*} (A : Set α) (a : α) : ({a} : Set α) ∈ Set.powerset A ↔ a ∈ A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一点集合の元は a だけです。したがって {a} の全要素が A に入るための必要十分条件は a ∈ A です。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (a : α) : ({a} : Set α) ∈ Set.powerset A ↔ a ∈ A := by
  constructor
  intro h
  apply h
  exact Set.mem_singleton_iff.mpr rfl
  intro ha
  intro x hx
  have heq : x = a := Set.mem_singleton_iff.mp hx
  subst x
  exact ha
```

</details>

## 第5問　空集合の冪集合は一点集合

空集合の冪集合には空集合そのものが一つだけ含まれます。集合の集合なので外延性は一段だけ使います。

```lean
example {α : Type*} : Set.powerset (∅ : Set α) = ({∅} : Set (Set α)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
空集合の部分集合に元があれば、その元は空集合にも属してしまいます。部分集合は空集合自身に限られるので、冪集合にはちょうど一つ元があります。

### Lean での証明

```lean
example {α : Type*} : Set.powerset (∅ : Set α) = ({∅} : Set (Set α)) := by
  apply Set.ext
  intro B
  constructor
  intro hB
  exact Set.Subset.antisymm hB (Set.empty_subset B)
  intro hB
  subst B
  exact Set.empty_subset (∅ : Set α)
```

</details>

## 第6問　冪集合の包含

A ⊆ B なら A の部分集合は B の部分集合でもあります。集合を取る `intro` と元を取る `intro` を区別しましょう。

```lean
example {α : Type*} (A B : Set α) (hAB : A ⊆ B) : Set.powerset A ⊆ Set.powerset B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A の部分集合を S とすると、S ⊆ A と A ⊆ B から S ⊆ B が従います。冪集合の包含はこの包含の推移性で説明できます。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) (hAB : A ⊆ B) : Set.powerset A ⊆ Set.powerset B := by
  intro S hS
  intro x hx
  have hxA : x ∈ A := hS hx
  exact hAB hxA
```

</details>

## 第7問　有限集合の要素数

`Finset α` は有限集合です。`Set α` とは別の型で、`card` は要素数を自然数で返します。同じ元を二度列挙しても一度だけ数えます。

```lean
example : ({1, 1, 2, 3} : Finset ℕ).card = 3 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有限集合の元を列挙するとき、同じ数を二度書いても元は増えません。異なる数は 1、2、3 の三つです。

### Lean での証明

```lean
example : ({1, 1, 2, 3} : Finset ℕ).card = 3 := by
  decide
```

</details>

## 第8問　二つの元を持つ集合の冪集合

`TextII.two` は自然数 1 と 2 からなる `Finset` です。空集合、二つの一点集合、集合自身の四つが部分集合です。

```lean
example : TextII.two.powerset = ({∅, {1}, {2}, {1, 2}} : Finset (Finset ℕ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1 と 2 をそれぞれ入れるかどうかで部分集合が決まります。どちらも入れない場合と両方を入れる場合も含めて四通りです。

### Lean での証明

```lean
example : TextII.two.powerset = ({∅, {1}, {2}, {1, 2}} : Finset (Finset ℕ)) := by
  decide
```

</details>

## 第9問　二つの元から作る部分集合の個数

1 と 2 のそれぞれを入れるか入れないかで四通りになります。

まず手で候補を挙げてから、有限個の計算で予想を確かめます。

```lean
example : TextII.two.powerset.card = 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの元ごとに「選ぶ」「選ばない」の二通りがあります。各部分集合が一通りに数えられるので、個数は 2 × 2 = 4 です。

### Lean での証明

```lean
example : TextII.two.powerset.card = 4 := by
  decide
```

</details>

## 第10問　冪集合の要素数

有限集合の各元について入れるか入れないかを選ぶと、一つの部分集合が決まります。n 個なら 2^n 通りです。Mathlib の定理を利用し、帰納法による一般証明はここでは扱いません。

```lean
example {α : Type*} (A : Finset α) : A.powerset.card = 2 ^ A.card := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
集合の各元について、部分集合に含めるか含めないかを独立に選べます。元が n 個なら選び方は 2 の n 乗通りで、どの部分集合もただ一通りに現れます。

### Lean での証明

```lean
example {α : Type*} (A : Finset α) : A.powerset.card = 2 ^ A.card := by
  exact Finset.card_powerset A
```

</details>

## 第11問　順序対の二つの成分

順序対は位置を区別します。第一成分と第二成分は異なる型でも構いません。今回は自然数と `Bool` の組です。

```lean
example : ((3, true) : ℕ × Bool).1 = 3 ∧ ((3, true) : ℕ × Bool).2 = true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
順序対 `(3, true)` は自然数と真理値を順に記録しています。成分を取り出すと、値とともにそれぞれの型も決まります。

### Lean での証明

```lean
example : ((3, true) : ℕ × Bool).1 = 3 ∧ ((3, true) : ℕ × Bool).2 = true := by
  constructor
  rfl
  rfl
```

</details>

## 第12問　順序対の等号と成分の等号

順序対が等しいことは、対応する二成分がそれぞれ等しいことと同値です。`congrArg f h` は等号 h の両辺に関数 f を適用します。

```lean
example {α β : Type*} (a c : α) (b d : β) : ((a, b) : α × β) = (c, d) ↔ a = c ∧ b = d := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
順序対が等しければ同じ位置の成分は等しく、逆に両成分が一致すれば組全体が一致します。二つの等式を同時に確かめる理由です。

### Lean での証明

```lean
example {α β : Type*} (a c : α) (b d : β) : ((a, b) : α × β) = (c, d) ↔ a = c ∧ b = d := by
  constructor
  intro h
  constructor
  exact congrArg (fun p : α × β => p.1) h
  exact congrArg (fun p : α × β => p.2) h
  intro h
  rcases h with ⟨hac, hbd⟩
  subst c
  subst d
  rfl
```

</details>

## 第13問　順序対は順番を区別する

(1, 2) と (2, 1) が等しいと仮定すると、第一成分が等しくなり矛盾します。

途中で `1 = 2` が分かると、どの条件に使えるでしょうか。

```lean
example : ((1, 2) : ℕ × ℕ) ≠ (2, 1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
(1, 2) と (2, 1) が等しければ第一成分も等しく、1 = 2 となります。順序対では成分の位置が情報の一部です。

### Lean での証明

```lean
example : ((1, 2) : ℕ × ℕ) ≠ (2, 1) := by
  intro h
  have hbad : (1 : ℕ) = 2 := congrArg (fun p : ℕ × ℕ => p.1) h
  norm_num at hbad
```

</details>

## 第14問　補足：Kuratowski の構成と第一成分

`TextII.kuratowski a b` は a の一点集合と a,b の集合を元とする集合です。通常の `Prod` とは別の構成です。ここでは完全な特徴付けではなく、第一成分 a が外側の集合のどの元にも属することを示します。

```lean
example {α : Type*} (a b : α) (S : Set α) (hS : S ∈ TextII.kuratowski a b) : a ∈ S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
Kuratowski の組を構成する集合は {a} と {a, b} です。どちらにも a が属するので、a と b が等しい場合も同じ結論になります。

### Lean での証明

```lean
example {α : Type*} (a b : α) (S : Set α) (hS : S ∈ TextII.kuratowski a b) : a ∈ S := by
  unfold TextII.kuratowski at hS
  rcases hS with h1 | h2
  subst S
  exact Set.mem_singleton_iff.mpr rfl
  subst S
  left
  rfl
```

</details>

## 第15問　直積の定義

`A : Set α` と `B : Set β` の直積は `Set (α × β)` 型です。順序対の型 α × β そのものとは異なります。

```lean
example {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) : (a, b) ∈ Set.prod A B ↔ a ∈ A ∧ b ∈ B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
直積への所属は、第一成分が A に入り、かつ第二成分が B に入ることです。成分ごとに異なる集合を調べます。

### Lean での証明

```lean
example {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) : (a, b) ∈ Set.prod A B ↔ a ∈ A ∧ b ∈ B := by
  rfl
```

</details>

## 第16問　直積への所属を証明する

第一成分が A に属し、第二成分が B に属するとき、順序対は直積の元です。

ここで示すのは `(a, b) ∈ A.prod B` です。

```lean
example {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ Set.prod A B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
順序対 (a,b) の第一成分 a は A に入り、第二成分 b は B に入る。この二つの事実が直積の所属条件のすべてなので、両方の仮定をその順に組み合わせて証明が完成する。

### Lean での証明

```lean
example {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ Set.prod A B := by
  constructor
  exact ha
  exact hb
```

</details>

## 第17問　直積から第一成分の所属を取り出す

p は順序対、`hp` は直積への所属の証明です。二種類の .1 の意味を意識します。

ここで示すのは `p.1 ∈ A` です。

```lean
example {α β : Type*} (A : Set α) (B : Set β) (p : α × β) (hp : p ∈ Set.prod A B) : p.1 ∈ A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
p が直積に属するという一つの仮定に、二つの所属条件が含まれます。第一成分についての結論には前半だけで十分です。

### Lean での証明

```lean
example {α β : Type*} (A : Set α) (B : Set β) (p : α × β) (hp : p ∈ Set.prod A B) : p.1 ∈ A := by
  exact hp.1
```

</details>

## 第18問　直積と存在量化

直積の元 z は A の元 a と B の元 b から作られた順序対である、と表現できます。

```lean
example {α β : Type*} (A : Set α) (B : Set β) (z : α × β) : z ∈ Set.prod A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = (a, b) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
直積に入る z からは二つの成分を取り出せます。逆に条件を満たす a と b で z = (a, b) と書ければ、z は直積の元です。

### Lean での証明

```lean
example {α β : Type*} (A : Set α) (B : Set β) (z : α × β) : z ∈ Set.prod A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = (a, b) := by
  constructor
  intro hz
  rcases z with ⟨a, b⟩
  exact ⟨a, hz.1, b, hz.2, rfl⟩
  intro h
  rcases h with ⟨a, ha, b, hb, heq⟩
  subst z
  exact ⟨ha, hb⟩
```

</details>

## 第19問　直積は一般に交換できない

1 だけの集合と 2 だけの集合を使います。(1,2) は一方の直積に属しますが、逆順の直積には属しません。両方の元の型は ℕ なので等号で比較できます。

```lean
example : Set.prod ({1} : Set ℕ) ({2} : Set ℕ) ≠ Set.prod ({2} : Set ℕ) ({1} : Set ℕ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
左の直積の元 (1, 2) は、右の直積の第一成分が 2 でなければならないという条件を満たしません。この一組で二集合を区別できます。

### Lean での証明

```lean
example : Set.prod ({1} : Set ℕ) ({2} : Set ℕ) ≠ Set.prod ({2} : Set ℕ) ({1} : Set ℕ) := by
  intro h
  have hp : ((1, 2) : ℕ × ℕ) ∈ Set.prod ({1} : Set ℕ) ({2} : Set ℕ) := ⟨rfl, rfl⟩
  rw [h] at hp
  have hbad : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp hp.1
  norm_num at hbad
```

</details>

## 第20問　有限集合の直積の要素数

A の元 m 通りのそれぞれに対して B の元 n 通りを選ぶので、直積は m*n 個です。`Finset.product` と `Finset.card` を使います。

```lean
example {α β : Type*} (A : Finset α) (B : Finset β) : (A.product B).card = A.card * B.card := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A の各元に対して、組にする B の元は B の要素数だけ選べます。第一成分が異なれば組も異なるので、全体の個数は積になります。

### Lean での証明

```lean
example {α β : Type*} (A : Finset α) (B : Finset β) : (A.product B).card = A.card * B.card := by
  exact Finset.card_product A B
```

</details>

## 第21問　三つの元の冪集合を列挙する

`TextII.Letter` は a,b,c の三つの異なる元からなる型です。`TextII.letters` はそれらを集めた有限集合です。空集合、一元集合三つ、二元集合三つ、三元集合一つを列挙します。

```lean
example : TextII.letters.powerset = ({∅, {TextII.Letter.a}, {TextII.Letter.b}, {TextII.Letter.c}, {TextII.Letter.a, TextII.Letter.b}, {TextII.Letter.a, TextII.Letter.c}, {TextII.Letter.b, TextII.Letter.c}, {TextII.Letter.a, TextII.Letter.b, TextII.Letter.c}} : Finset (Finset TextII.Letter)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
a, b, c のそれぞれを入れるか決めます。元の個数で分ければ、空集合が一つ、一点集合が三つ、二点集合が三つ、全体が一つです。これで過不足なく八つになります。

### Lean での証明

```lean
example : TextII.letters.powerset = ({∅, {TextII.Letter.a}, {TextII.Letter.b}, {TextII.Letter.c}, {TextII.Letter.a, TextII.Letter.b}, {TextII.Letter.a, TextII.Letter.c}, {TextII.Letter.b, TextII.Letter.c}, {TextII.Letter.a, TextII.Letter.b, TextII.Letter.c}} : Finset (Finset TextII.Letter)) := by
  decide
```

</details>

## 第22問　三つの元の冪集合の要素数

部分集合を要素数ごとに分類すると 1+3+3+1=8 個です。

式を整理して `2 ^ TextII.letters.card = 8` という形で考えてみましょう。

```lean
example : TextII.letters.powerset.card = 8 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
a, b, c は相異なるので元の個数は 3 です。各元に対して入れる・入れないの二通りがあります。したがって冪集合の要素数は 2³ = 8 です。

### Lean での証明

```lean
example : TextII.letters.powerset.card = 8 := by
  rw [TextII.powersetCard]
  decide
```

</details>

## 第23問　発展：相異なる三元の冪集合の要素数

具体的な `Letter` から任意の型 α へ一般化します。等号が決定可能で、a,b,c が相異なるという仮定を使います。今回は三元集合の要素数に関する Mathlib の定理を利用します。

```lean
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).powerset.card = 8 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
三つの元が相異なるので、各元を含めるかどうかは独立に選べます。選び方は 2³ = 8 通りで、どれも異なる部分集合を与えます。

### Lean での証明

```lean
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).powerset.card = 8 := by
  have hcard : ({a, b, c} : Finset α).card = 3 := Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  norm_num [TextII.powersetCard, hcard]
```

</details>

## 第24問　A × B の列挙

`TextII.exerciseA` は 1,2,3、`TextII.exerciseB` は 4,5 からなる有限集合です。各第一成分に対して二つの第二成分があります。

```lean
example : TextII.exerciseA.product TextII.exerciseB = ({(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)} : Finset (ℕ × ℕ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第一成分を 1, 2, 3 のどれかに固定し、それぞれに第二成分 4, 5 を組み合わせます。どの順序対もこのどれかに一致し、列挙した六組はすべて直積に属します。

### Lean での証明

```lean
example : TextII.exerciseA.product TextII.exerciseB = ({(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)} : Finset (ℕ × ℕ)) := by
  decide
```

</details>

## 第25問　B × A の列挙

先ほどの A × B と順序を交換します。A は 1, 2, 3 から、B は 4, 5 からなる有限集合です。

```lean
example : TextII.exerciseB.product TextII.exerciseA = ({(4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3)} : Finset (ℕ × ℕ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
B × A は第一成分が 4 の三組 (4,1), (4,2), (4,3) と、5 の三組 (5,1), (5,2), (5,3) からなります。どの組も第一成分は B、第二成分は A に入ります。例えば (4,1) は A × B には入りません。

### Lean での証明

```lean
example : TextII.exerciseB.product TextII.exerciseA = ({(4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3)} : Finset (ℕ × ℕ)) := by
  decide
```

</details>

## 第26問　直積の要素数

元の集合の要素数は 3 と 2 です。直積の要素数の公式を再利用します。

ここで示すのは `(TextII.exerciseA.product TextII.exerciseB).card = 6` です。

```lean
example : (TextII.exerciseA.product TextII.exerciseB).card = 6 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第一成分の選び方は三通りです。どの第一成分に対しても第二成分の選び方は二通りなので、積の法則から直積の要素数は 3 × 2 = 6 です。

### Lean での証明

```lean
example : (TextII.exerciseA.product TextII.exerciseB).card = 6 := by
  refine (Finset.card_product TextII.exerciseA TextII.exerciseB).trans ?_
  decide
```

</details>

## 第27問　B の冪集合を列挙する

B の元は 4 と 5 です。今度は順序対ではなく、B の全ての部分集合を数えます。

まず手で候補を挙げてから、有限個の計算で予想を確かめます。

```lean
example : TextII.exerciseB.powerset = ({∅, {4}, {5}, {4, 5}} : Finset (Finset ℕ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
B の元は 4 と 5 です。どちらも選ばない、4 だけを選ぶ、5 だけを選ぶ、両方を選ぶ、の四通りがすべてです。空集合と B 自身も部分集合に含まれます。

### Lean での証明

```lean
example : TextII.exerciseB.powerset = ({∅, {4}, {5}, {4, 5}} : Finset (Finset ℕ)) := by
  decide
```

</details>

## 第28問　B の冪集合の要素数

二つの元を持つ B の冪集合には 2^2 = 4 個の部分集合が含まれます。

式を整理して `2 ^ TextII.exerciseB.card = 4` という形で考えてみましょう。

```lean
example : TextII.exerciseB.powerset.card = 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
B は二つの異なる元をもちます。冪集合の個数の公式を使うと 2² = 4 です。全候補を列挙しなくても、各元の採否で個数を確かめられました。

### Lean での証明

```lean
example : TextII.exerciseB.powerset.card = 4 := by
  rw [TextII.powersetCard]
  decide
```

</details>

## 第29問　空集合との直積

任意の集合 A と空集合との直積は空集合です。第二成分を選べないためです。外延性を一段だけ適用し、連言と `False` の問題に変換します。

```lean
example {α β : Type*} (A : Set α) : Set.prod A (∅ : Set β) = (∅ : Set (α × β)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
仮に直積に元があると、その第二成分は空集合に属さなくてはなりません。これは不可能なので直積に元はありません。外延性によって直積は空集合と一致します。

### Lean での証明

```lean
example {α β : Type*} (A : Set α) : Set.prod A (∅ : Set β) = (∅ : Set (α × β)) := by
  apply Set.ext
  intro p
  constructor
  intro h
  exact h.2
  intro hf
  exact False.elim hf
```

</details>
