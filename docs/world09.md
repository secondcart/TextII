# 第9回　冪集合と直積

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

空集合の冪集合には、元がいくつあるでしょうか。空集合と別の集合との直積ではどうでしょうか。

全29問。部分集合を一つの元として扱い、順序対から直積を調べます。有限集合の列挙は紙で、数え上げは一般の公式でも確かめましょう。各問の解答は必要なときだけ開いてください。


## 第1問　冪集合の定義

A の冪集合の元は A の部分集合です。`A : Set α` ならば冪集合の型は `Set (Set α)` です。`Set.powerset A` はゴールでは `𝒫 A` と表示されます。元が一つもない集合の冪集合には何が入るでしょうか。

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

空集合はどんな集合の部分集合でもあります。第1問の所属と包含の対応を使い、第6回で得た空集合の包含の定理を思い出しましょう。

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

今回は元の集合 A 自身を、冪集合の一つの元として扱います。A の任意の元はどの集合に属しますか。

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

一点集合が A の部分集合であることを、唯一の元が A に属するという条件に置き換えます。第6回の一点集合への所属の定理を使いましょう。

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

空集合の部分集合にはどのような集合があり得るでしょうか。第6回の外延性と、互いの包含から集合の等号を得る方法を組み合わせます。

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
  ext B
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

## 第7問　有限集合では重複を数えない

`Finset α` は有限集合の型、`A.card` はその要素数です。等号を判定できる型 `[DecidableEq α]` では `insert a A` と書いて新しい元を加えられます。すでに入っている元なら集合は変わりません。例えば 1, 1, 2, 3 を列挙しても異なる元は三つです。今回は具体的な数によらず、重複を加えても要素数が変わらないことを示します。

```lean
example {α : Type*} [DecidableEq α] (A : Finset α) (a : α) (ha : a ∈ A) : (insert a A).card = A.card := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
a が既に A に入っているなら、a を加えても元は増えず集合は A のままです。集合の等号を要素数の式に代入すると、要素数も同じになります。

### Lean での証明

```lean
example {α : Type*} [DecidableEq α] (A : Finset α) (a : α) (ha : a ∈ A) : (insert a A).card = A.card := by
  have he : insert a A = A := Finset.insert_eq_of_mem ha
  rw [he]
```

</details>

## 第8問　一点集合は有限集合の冪集合に属するか

`TextII.two` は自然数 1 と 2 からなる有限集合です。`A.powerset` も有限集合で、元は A の有限部分集合です。第4問と同様に、一点集合への所属を等号に直して考えます。

```lean
example (n : ℕ) (hn : n ∈ TextII.two) : ({n} : Finset ℕ) ∈ TextII.two.powerset := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一点集合の元は n だけです。n がもとの有限集合に属するなら一点集合はその部分集合になり、冪集合の元になります。

### Lean での証明

```lean
example (n : ℕ) (hn : n ∈ TextII.two) : ({n} : Finset ℕ) ∈ TextII.two.powerset := by
  rw [Finset.mem_powerset]
  intro x hx
  rw [Finset.mem_singleton] at hx
  subst x
  exact hn
```

</details>

## 第9問　冪集合から元の候補を取り出す

有限集合の冪集合の元 S を一つ取り、さらに S の元 x を取ります。x がもとの集合の元に限られることを、包含と列挙された有限集合への所属を使って示しましょう。有限集合の所属にも、第6回の集合と同様に挿入した元との等号か、残りの集合への所属か、という選言が現れます。

```lean
example (S : Finset ℕ) (hS : S ∈ TextII.two.powerset) (x : ℕ) (hx : x ∈ S) : x = 1 ∨ x = 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
S はもとの集合の部分集合なので、S のどの元も 1 または 2 です。したがって、1 と 2 のそれぞれを含めるかどうかで四つの部分集合ができます。有限集合の具体的な列挙は紙でも確かめられます。

### Lean での証明

```lean
example (S : Finset ℕ) (hS : S ∈ TextII.two.powerset) (x : ℕ) (hx : x ∈ S) : x = 1 ∨ x = 2 := by
  rw [Finset.mem_powerset] at hS
  have ht : x ∈ TextII.two := hS hx
  unfold TextII.two at ht
  rw [Finset.mem_insert, Finset.mem_singleton] at ht
  exact ht
```

</details>

### 紙で考える課題

集合 A = {1, 2, 3} の部分集合を要素数 0、1、2、3 ごとにすべて書き出し、全部で何個あるか確かめましょう。また、A の列挙で 1 をもう一度書いても部分集合の個数が変わらない理由を説明しましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

| 要素数 | 部分集合 | 個数 |
| --- | --- | ---: |
| 0 | ∅ | 1 |
| 1 | {1}, {2}, {3} | 3 |
| 2 | {1, 2}, {1, 3}, {2, 3} | 3 |
| 3 | {1, 2, 3} | 1 |

全部で 1 + 3 + 3 + 1 = 8 個です。1 を重複して列挙しても元の集合は変わらず、部分集合も増えません。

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

順序対が等しいことは、対応する二成分がそれぞれ等しいことと同値です。`congrArg f h` は等号 h の両辺に関数 f を適用します。`Prod.fst` と `Prod.snd` はそれぞれ第一成分と第二成分を取り出す関数です。逆向きでは、二成分の等号から組全体の等号を作る `Prod.ext` を使います。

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
  exact congrArg Prod.fst h
  exact congrArg Prod.snd h
  intro h
  rcases h with ⟨hac, hbd⟩
  apply Prod.ext
  exact hac
  exact hbd
```

</details>

## 第13問　順序対は順番を区別する

成分を入れ替えると順序対は一般に別物になります。第12問のように等号の両辺から第一成分を取り出し、仮にこの二組が等しいとしたら何が従うか考えましょう。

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
  have hbad : (1 : ℕ) = 2 := congrArg Prod.fst h
  norm_num at hbad
```

</details>

## 第14問　Kuratowski の構成と第一成分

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

### 紙で考える課題

a = b のとき、Kuratowski の組 {{a}, {a, b}} はどのような集合になるでしょうか。外側の元の個数と、その元の個数を区別してください。

<details>
<summary>紙の課題の解答例を開く</summary>

a = b なら {a, b} = {a} です。したがって {{a}, {a, b}} = {{a}} です。外側の集合には一点集合 {a} が唯一の元として入り、その内側の集合にも a が唯一の元として入ります。Kuratowski の組自体が a や {a} に等しいという意味ではありません。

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

第15問の直積の定義を、所属の証明を組み立てるために使います。第2回の連言の作り方と比較しましょう。

```lean
example {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ Set.prod A B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
順序対 (a,b) の第一成分 a は A に入り、第二成分 b は B に入ります。この二つの事実が直積の所属条件のすべてなので、両方の仮定をその順に組み合わせて証明が完成します。

### Lean での証明

```lean
example {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ Set.prod A B := by
  constructor
  exact ha
  exact hb
```

</details>

## 第17問　直積から第一成分の所属を取り出す

p は順序対、`hp` は直積への所属の証明です。`p.1` は第一成分そのものですが、`hp.1` は第一成分が指定された集合に属するという証明です。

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

A の元 m 通りのそれぞれに対して B の元 n 通りを選ぶので、直積は m × n 個です。ここから有限集合の直積は `A ×ˢ B` と書きます。`Finset.product A B` と同じ直積ですが、Mathlib の定理の表記に合わせると `rw [Finset.card_product]` で直接書き換えられます。型が `Finset (α × β)` になる点にも注意しましょう。

```lean
example {α β : Type*} (A : Finset α) (B : Finset β) : (A ×ˢ B).card = A.card * B.card := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A の各元に対して、組にする B の元は B の要素数だけ選べます。第一成分が異なれば組も異なるので、全体の個数は積になります。

### Lean での証明

```lean
example {α β : Type*} (A : Finset α) (B : Finset β) : (A ×ˢ B).card = A.card * B.card := by
  exact Finset.card_product A B
```

</details>

## 第21問　三元集合の冪集合に二元集合が属する

`TextII.Letter` は a,b,c の三つの異なる元を持つ型、`TextII.letters` はそれらを集めた有限集合です。第8・9問の方法で、a と c の二元集合がこの冪集合に属することを確かめましょう。所属条件の選言でどの枝に進むかを考えます。

二つの候補を一つずつ調べる練習です。この問題では `decide` を使わずに進めましょう。

```lean
example : ({TextII.Letter.a, TextII.Letter.c} : Finset TextII.Letter) ∈ TextII.letters.powerset := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二元集合の任意の元は a または c です。a は三元集合の最初の候補、c は最後の候補に一致します。両方の枝で所属を示したので二元集合は部分集合であり、冪集合の元です。

### Lean での証明

```lean
example : ({TextII.Letter.a, TextII.Letter.c} : Finset TextII.Letter) ∈ TextII.letters.powerset := by
  rw [Finset.mem_powerset]
  intro x hx
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with ha | hc
  subst x
  unfold TextII.letters
  rw [Finset.mem_insert]
  left
  rfl
  subst x
  unfold TextII.letters
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  right
  right
  rfl
```

</details>

## 第22問　三元の有限集合に冪集合の公式を適用する

元の並び方や具体的な値は知らず、集合 A の要素数が 3 という情報だけが与えられています。部分集合を全部列挙するのではなく、第10問で得た公式と要素数の仮定を組み合わせます。

```lean
example {α : Type*} (A : Finset α) (hA : A.card = 3) : A.powerset.card = 8 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
A の元は具体的に分からなくても、要素数が 3 と分かれば、冪集合の要素数は 2³ = 8 と求められます。

### Lean での証明

```lean
example {α : Type*} (A : Finset α) (hA : A.card = 3) : A.powerset.card = 8 := by
  rw [TextII.powersetCard]
  rw [hA]
  norm_num
```

</details>

## 第23問　相異なる三元の冪集合の要素数

第22問では要素数 3 を仮定しました。今回は任意の型 α で、列挙した三元が相異なるという仮定から要素数 3 自体を導きます。等号を判定できる `[DecidableEq α]` と三元集合の要素数に関する Mathlib の定理を利用します。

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

## 第24問　有限集合の直積への所属

`TextII.exerciseA = {1, 2, 3}`、`TextII.exerciseB = {4, 5}` です。直積への所属はどちらの成分について、どの集合への所属を示せばよいでしょうか。第16問の考え方を、有限集合についての書き換えで試します。

順序対を成分ごとに調べる練習です。この問題では `decide` を使わずに進めましょう。

```lean
example : (2, 5) ∈ TextII.exerciseA ×ˢ TextII.exerciseB := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第一成分 2 は A の二番目の候補です。第二成分 5 は B の二番目の候補です。両方の所属が成り立つので (2,5) は直積に属します。

### Lean での証明

```lean
example : (2, 5) ∈ TextII.exerciseA ×ˢ TextII.exerciseB := by
  rw [Finset.mem_product]
  constructor
  unfold TextII.exerciseA
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  right
  left
  rfl
  unfold TextII.exerciseB
  rw [Finset.mem_insert, Finset.mem_singleton]
  right
  rfl
```

</details>

## 第25問　直積の順序を入れ替える

A と B の直積に属する任意の組を考えます。集合の順序を入れ替えるなら組の成分をどのように対応させればよいでしょうか。第24問と同じ所属条件を、今度は仮定にも使います。

```lean
example (a b : ℕ) (hab : (a, b) ∈ TextII.exerciseA ×ˢ TextII.exerciseB) : (b, a) ∈ TextII.exerciseB ×ˢ TextII.exerciseA := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
(a,b) が A × B に属するなら、a は A、b は B に属します。したがって、順序を入れ替えた (b,a) は B × A に属します。A × B と B × A が等しいという意味ではありません。

### Lean での証明

```lean
example (a b : ℕ) (hab : (a, b) ∈ TextII.exerciseA ×ˢ TextII.exerciseB) : (b, a) ∈ TextII.exerciseB ×ˢ TextII.exerciseA := by
  rw [Finset.mem_product] at hab
  rw [Finset.mem_product]
  exact ⟨hab.2, hab.1⟩
```

</details>

### 紙で考える課題

A = {1, 2, 3}、B = {4, 5} として、A × B と B × A の元をすべて列挙しましょう。二つの直積に共通の元はありますか。理由も説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

- A × B = {(1,4), (1,5), (2,4), (2,5), (3,4), (3,5)}。
- B × A = {(4,1), (4,2), (4,3), (5,1), (5,2), (5,3)}。

共通の元はありません。共通の順序対であれば、その第一成分が A と B の両方に属するはずですが、A と B は共通の元を持たないからです。成分の順序を交換すれば対応付けられますが、二つの直積は同じ集合ではありません。

</details>

## 第26問　直積の公式を要素数の仮定に適用する

今度は具体的な元を指定せず、二つの有限集合の要素数だけを仮定します。`A ×ˢ B` の記法なら、第20問の公式でその要素数を直接書き換えられます。

```lean
example {α β : Type*} (A : Finset α) (B : Finset β) (hA : A.card = 3) (hB : B.card = 2) : (A ×ˢ B).card = 6 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第一成分の選び方は三通り、第二成分の選び方は二通りです。直積の公式で要素数の積に直せば、具体的な元を知らなくても 3 × 2 = 6 と求められます。

### Lean での証明

```lean
example {α β : Type*} (A : Finset α) (B : Finset β) (hA : A.card = 3) (hB : B.card = 2) : (A ×ˢ B).card = 6 := by
  rw [Finset.card_product]
  rw [hA, hB]
```

</details>

## 第27問　部分集合にならない有限集合

B の元は 4 と 5 です。任意の有限集合 S が 6 を含むと仮定します。S が B の冪集合の元ではないことを証明しましょう。第9問のように冪集合の所属を包含に直し、B の元の候補を調べます。

```lean
example (S : Finset ℕ) (h : 6 ∈ S) : S ∉ TextII.exerciseB.powerset := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
S が B の部分集合なら、S の元 6 は B の元にもなります。しかし B の元は 4 と 5 だけで、6 はどちらにも等しくありません。したがって S は B の冪集合に属しません。

### Lean での証明

```lean
example (S : Finset ℕ) (h : 6 ∈ S) : S ∉ TextII.exerciseB.powerset := by
  intro hS
  rw [Finset.mem_powerset] at hS
  have h6 : 6 ∈ TextII.exerciseB := hS h
  unfold TextII.exerciseB at h6
  rw [Finset.mem_insert, Finset.mem_singleton] at h6
  rcases h6 with h4 | h5
  norm_num at h4
  norm_num at h5
```

</details>

## 第28問　冪集合と直積の公式を組み合わせる

要素数が 3 と 2 の有限集合から、それぞれ一つの部分集合を選ぶ場合を考えます。二つの冪集合の直積の個数は、元の集合を列挙せずに、二つの公式を組み合わせて求められます。

```lean
example {α β : Type*} (A : Finset α) (B : Finset β) (hA : A.card = 3) (hB : B.card = 2) : (A.powerset ×ˢ B.powerset).card = 32 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
A の部分集合は 2³ = 8 通り、B の部分集合は 2² = 4 通りです。一つずつ選ぶ順序対は積の法則から 8 × 4 = 32 通りになります。

### Lean での証明

```lean
example {α β : Type*} (A : Finset α) (B : Finset β) (hA : A.card = 3) (hB : B.card = 2) : (A.powerset ×ˢ B.powerset).card = 32 := by
  rw [Finset.card_product]
  rw [TextII.powersetCard, TextII.powersetCard]
  rw [hA, hB]
  norm_num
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

次の回以降の分岐に備えて、二つの値の等式から部分型の元の等式を作る `Subtype.ext` と、中間の元を介して関係をつなぐ `trans` も解放します。例えば等式 h : x = y と k : y = z があれば `h.trans k` は x = z の証明になります。今回は使用する必要はありません。

### Lean での証明

```lean
example {α β : Type*} (A : Set α) : Set.prod A (∅ : Set β) = (∅ : Set (α × β)) := by
  ext p
  constructor
  intro h
  exact h.2
  intro hf
  exact False.elim hf
```

### 第9回のまとめ

#### 冪集合と包含
冪集合の元は元の集合の部分集合です。有限集合でも `Finset.mem_powerset` によって所属を包含に直せます。空集合にも部分集合が一つあります。空集合自身です。したがって空集合の冪集合は一点集合です。

#### 順序対と直積
順序対の等号は成分ごとの等号です。直積への所属は各成分の所属の連言です。一方が空集合なら、その成分を選べないため直積は空です。集合の順番を変えるなら順序対の成分も入れ替えます。

#### 有限集合の数え上げ
n 元集合の冪集合は 2ⁿ 個、m 元集合と n 元集合の直積は m × n 個です。第28問では二つの公式を組み合わせました。元を知らなくても要素数から数えられます。

#### 証明と論理
この回のゲーム内の証明では排中律を使う場合分けや背理法は必要ありませんでした。与えられた選言の分解や、実際の等号・所属の証明から推論しました。ただし数え上げの一般公式は Mathlib から利用しており、その内部の公理への依存まで主張しているわけではありません。

#### 次に学べる二つの回

順序対の集合で「どの二つの元が関係するか」を表すのが[第10回「二項関係」](world10.md) です。「一つの入力に出力がただ一つ」という条件に注目するのが[第13回「写像」](world13.md) です。どちらからでも始められます。

</details>

### 紙で考える課題

空集合どうしの直積は何でしょうか。一般に A × B が空集合になるのはどのようなときでしょうか。必要条件と十分条件の両方を、成分を選べるかどうかから説明しましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

∅ × ∅ = ∅ です。一般に A × B = ∅ であることは、A = ∅ または B = ∅ であることと同値です。一方の集合が空なら、その成分を選べないので直積は空になります。逆に、A と B がともに空でないなら、それぞれから a と b を一つ選べて (a,b) が直積に属します。よって直積は空ではありません。この逆向きの一般的な読み替えには古典論理を使います。ゲームの第29問（片方が空なら直積は空）は排中律を使わずに示せます。

</details>
