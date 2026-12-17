# 第6回　集合と要素

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全24問。所属・包含・集合の等号を論理式に直すことが目標です。各問の解答は必要なときだけ開いてください。

## 第1問　列挙した集合への所属

集合は要素の集まりです。`Set ℤ` は整数を元とする集合の型です。1 が 1, 2, 3 からなる集合に属することを、選言と等号の証明に帰着させます。

```lean
example : (1 : ℤ) ∈ ({1, 2, 3} : Set ℤ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
列挙した集合に属することは、候補のどれか一つと等しいことです。1 は最初の候補に一致するので、ほかの二つと比較する必要はありません。

### Lean での証明

```lean
example : (1 : ℤ) ∈ ({1, 2, 3} : Set ℤ) := by
  change (1 : ℤ) = 1 ∨ 1 = 2 ∨ 1 = 3
  left
  rfl
```

</details>

## 第2問　列挙した集合への非所属

4 はどの要素とも等しくありません。非所属は所属の否定です。選言の三つの場合をそれぞれ否定します。

```lean
example : (4 : ℤ) ∉ ({1, 2, 3} : Set ℤ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
4 は 1、2、3 のいずれとも異なります。所属を示すときには一つの一致で十分でしたが、非所属を示すにはすべての候補を排除します。

### Lean での証明

```lean
example : (4 : ℤ) ∉ ({1, 2, 3} : Set ℤ) := by
  change ¬ ((4 : ℤ) = 1 ∨ 4 = 2 ∨ 4 = 3)
  intro h
  rcases h with h1 | h2 | h3
  norm_num at h1
  norm_num at h2
  norm_num at h3
```

</details>

## 第3問　条件で定めた集合への所属

`Set α` は定義上 `α → Prop` です。`TextII.squareBelowFour` は平方が4未満の実数全体を表します。要素を列挙しなくても集合を定義できます。

```lean
example : (1 : ℝ) ∈ TextII.squareBelowFour := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
集合を定める条件に 1 を代入すると 1² < 4 です。この不等式が真であることが、そのまま 1 がこの集合に属する理由です。

### Lean での証明

```lean
example : (1 : ℝ) ∈ TextII.squareBelowFour := by
  change (1 : ℝ) ^ 2 < 4
  norm_num
```

</details>

## 第4問　所属の仮定から条件を取り出す

今度は所属が仮定にあります。`change ... at` は目標ではなく指定した仮定の表現を変えます。

```lean
example (x : ℝ) (hx : x ∈ TextII.squareBelowFour) : x ^ 2 < 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
条件で定義された集合では、所属の証明に条件の証明が含まれています。今回は x が属するという仮定だけで x² < 4 が得られます。

### Lean での証明

```lean
example (x : ℝ) (hx : x ∈ TextII.squareBelowFour) : x ^ 2 < 4 := by
  change x ^ 2 < 4 at hx
  exact hx
```

</details>

## 第5問　外延性：要素の順序は関係ない

集合の等号は要素が一致することを意味します。`ext x` は任意の整数 x の所属条件が同値であるというゴールに変えます。選言は右結合です。

```lean
example : ({1, 2, 3} : Set ℤ) = {3, 2, 1} := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
左右のどちらに属する場合も、元は 1、2、3 のどれかです。列挙順を変えると選言の並びは変わりますが、所属できる元は変わりません。

### Lean での証明

```lean
example : ({1, 2, 3} : Set ℤ) = {3, 2, 1} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  intro h
  rcases h with h1 | h2 | h3
  exact Or.inr (Or.inr h1)
  exact Or.inr (Or.inl h2)
  exact Or.inl h3
  intro h
  rcases h with h3 | h2 | h1
  exact Or.inr (Or.inr h3)
  exact Or.inr (Or.inl h2)
  exact Or.inl h1
```

</details>

## 第6問　外延性：重複しても同じ集合

同じ要素が複数回記述されても集合は変わりません。前問で学んだ外延性と、同じ命題を二度選言しても意味が変わらないことを使います。

```lean
example : ({1, 1, 2, 3} : Set ℤ) = {1, 2, 3} := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1 を二度書いても、元が 1 に等しいかどうかという判定は一度で足ります。集合では同じ元の出現回数を数えないからです。

### Lean での証明

```lean
example : ({1, 1, 2, 3} : Set ℤ) = {1, 2, 3} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [← or_assoc, or_self]
```

</details>

## 第7問　部分集合の定義

部分集合は制限付き全称量化です。Lean の包含では対象 x は暗黙引数ですが、右辺では明示引数です。

```lean
example {α : Type*} (A B : Set α) : (A ⊆ B) ↔ (∀ x : α, x ∈ A → x ∈ B) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
包含 A ⊆ B は、任意の元について A への所属から B への所属を導けることです。元を一つずつ追えるので、A が無限集合でも同じ定義を使えます。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) : (A ⊆ B) ↔ (∀ x : α, x ∈ A → x ∈ B) := by
  constructor
  intro h
  intro x hx
  exact h hx
  intro h
  intro x hx
  exact h x hx
```

</details>

## 第8問　一点集合の包含と subst

一点集合の元は、その唯一の要素に等しいです。`subst` は等号を利用して変数を置換し、関連する仮定も整理します。

```lean
example : ({1} : Set ℤ) ⊆ {1, 2} := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
左の集合から取った元は必ず 1 に等しく、右にも 1 が挙げられています。右に 2 という余分な元があっても、この向きの包含には影響しません。

### Lean での証明

```lean
example : ({1} : Set ℤ) ⊆ {1, 2} := by
  intro x hx
  have heq : x = 1 := Set.mem_singleton_iff.mp hx
  subst x
  simp
```

</details>

## 第9問　部分集合の推移性

A の任意の元は B に属し、B の任意の元は C に属します。前ワールドの前件肯定を二回使います。

```lean
example {α : Type*} (A B C : Set α) (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A のどの元もまず B に入り、さらに C に入ります。二つの包含を使う間、同じ元を追い続けることが推移性の理由です。

### Lean での証明

```lean
example {α : Type*} (A B C : Set α) (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  intro x hx
  have hxB : x ∈ B := hAB hx
  apply hBC
  exact hxB
```

</details>

## 第10問　等号と双方向の包含

集合の等号を二つの包含関係に帰着させる重要命題です。順方向は等しい集合を置き換え、逆方向は外延性を利用します。

```lean
example {α : Type*} (A B : Set α) : A = B ↔ A ⊆ B ∧ B ⊆ A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
A = B なら、どちらに属する元ももう一方に属します。逆に両方向の包含があれば任意の x について x ∈ A と x ∈ B は同値です。集合の外延性により A = B です。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) : A = B ↔ A ⊆ B ∧ B ⊆ A := by
  constructor
  intro h
  subst B
  constructor
  intro x hx
  exact hx
  intro x hx
  exact hx
  intro h
  rcases h with ⟨hAB, hBA⟩
  ext x
  constructor
  intro hx
  exact hAB hx
  intro hx
  exact hBA hx
```

</details>

## 第11問　双方向の包含から等号を得る

前問で証明した内容は Mathlib にも `Set.Subset.antisymm` として用意されています。一般の定理を使う練習です。

```lean
example {α : Type*} (A B : Set α) (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一方の集合にしか属さない元は、二つの包含のどちらかに反します。両方向の包含があるとき、二集合の所属条件は一致します。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B := by
  exact Set.Subset.antisymm hAB hBA
```

</details>

## 第12問　平方の条件と開区間の一致

平方が4未満の実数全体が開区間 (-2, 2) に一致することを証明します。集合の部分は外延性、残りは実数の不等式です。平方の非負性と積の正性を使います。

```lean
example : TextII.squareBelowFour = Set.Ioo (-2 : ℝ) 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x² < 4 なら x ≤ −2 と x ≥ 2 はともに不可能なので −2 < x < 2 です。逆にこの区間では 2−x と 2+x がともに正で、積 4−x² も正です。等号になる二つの端点は含まれません。

### Lean での証明

```lean
example : TextII.squareBelowFour = Set.Ioo (-2 : ℝ) 2 := by
  ext x
  change x ^ 2 < 4 ↔ -2 < x ∧ x < 2
  constructor
  intro hx
  constructor
  by_contra hn
  have h : x ≤ -2 := le_of_not_gt hn
  nlinarith [sq_nonneg (x + 2)]
  by_contra hn
  have h : 2 ≤ x := le_of_not_gt hn
  nlinarith [sq_nonneg (x - 2)]
  intro h
  rcases h with ⟨hl, hr⟩
  nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hl)]
```

</details>

## 第13問　空集合は任意の集合の部分集合

空集合には元がないので、包含の反例は存在しません。定義から証明します。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。

```lean
example {α : Type*} (A : Set α) : (∅ : Set α) ⊆ A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
空集合が A に含まれないなら、空集合に入り A に入らない元が必要です。そもそも空集合に元がないので、このような反例は作れません。

### Lean での証明

```lean
example {α : Type*} (A : Set α) : (∅ : Set α) ⊆ A := by
  intro x hx
  change False at hx
  exact False.elim hx
```

</details>

## 第14問　空集合の一意性

E と F がともに元を持たないと仮定します。空集合の存在自体ではなく、同じ型の元からなる空集合の一意性を証明します。集合の相互包含による等号を再利用します。

```lean
example {α : Type*} (E F : Set α) (hE : ∀ x : α, x ∉ E) (hF : ∀ x : α, x ∉ F) : E = F := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
E にも F にも元がなければ、どの元についても両方の所属条件が偽です。したがって所属条件は一致し、外延性によって E = F です。

### Lean での証明

```lean
example {α : Type*} (E F : Set α) (hE : ∀ x : α, x ∉ E) (hF : ∀ x : α, x ∉ F) : E = F := by
  apply (TextII.eqIffSubsetBoth E F).mpr
  constructor
  intro x hx
  exact False.elim (hE x hx)
  intro x hx
  exact False.elim (hF x hx)
```

</details>

## 第15問　集合を要素とする集合

整数を元とする集合 `Set ℤ` と、集合を元とする `Set (Set ℤ)` は別の型です。左辺は `Set ℤ` なので右辺の元になれます。

```lean
example : ({1} : Set ℤ) ∈ ({{1}} : Set (Set ℤ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
外側の一元集合の唯一の元は、1 だけを含む集合です。所属の左側にある対象も集合なので、二つの集合の等号を確かめることになります。

### Lean での証明

```lean
example : ({1} : Set ℤ) ∈ ({{1}} : Set (Set ℤ)) := by
  simp
```

</details>

## 第16問　混合集合：数の符号の所属

C は数1と一点集合(1)を元に持ちます。Lean では元の型を統一するため、数・一点集合・空集合の符号を `TextII.Obj` という型にまとめます。`mixedC` は `num 1` と `single (num 1)` の集合です。一般の集合論の実装ではありません。

```lean
example : TextII.Obj.num 1 ∈ TextII.mixedC := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`mixedC` に列挙した一方は数 1 の符号です。もう一方は数 1 を一重に包んだ符号で、二つは異なる対象です。

### Lean での証明

```lean
example : TextII.Obj.num 1 ∈ TextII.mixedC := by
  simp [TextII.mixedC]
```

</details>

## 第17問　混合集合：一点集合の符号の所属

`Obj.single (Obj.num 1)` は一点集合の符号です。実際の `Set Obj` 型の一点集合とは別の対象です。

```lean
example : TextII.Obj.single (TextII.Obj.num 1) ∈ TextII.mixedC := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
数 1 を一重に包んだ符号は `mixedC` の第二の元です。数そのものと、数を含む一元集合を区別するために二種類の符号を使いました。

### Lean での証明

```lean
example : TextII.Obj.single (TextII.Obj.num 1) ∈ TextII.mixedC := by
  simp [TextII.mixedC]
```

</details>

## 第18問　混合集合：二重の一点集合は元ではない

二重の一点集合の符号は `mixedC` の二つの元のどちらとも異なります。`Obj` の異なるコンストラクタは等しくなく、`single` の等号は中身の等号に帰着します。

```lean
example : TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1)) ∉ TextII.mixedC := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`mixedC` に挙げたのは数 1 の符号と一重に包んだ符号だけです。二重に包むと、どちらとも異なる第三の対象になります。

### Lean での証明

```lean
example : TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1)) ∉ TextII.mixedC := by
  simp [TextII.mixedC]
```

</details>

## 第19問　混合集合：二重の一点集合に対応する部分集合

前問と対になります。ここで左辺は `Obj` の符号そのものではなく、その符号を唯一の元とする `Set Obj` です。包含は元の所属を示すことです。

```lean
example : ({TextII.Obj.single (TextII.Obj.num 1)} : Set TextII.Obj) ⊆ TextII.mixedC := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
左の集合の唯一の元は一重に包んだ 1 の符号で、`mixedC` の元です。左の集合全体が `mixedC` の部分集合であることと、左の集合を表す符号が `mixedC` の元であることは別の主張です。

### Lean での証明

```lean
example : ({TextII.Obj.single (TextII.Obj.num 1)} : Set TextII.Obj) ⊆ TextII.mixedC := by
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  simp [TextII.mixedC]
```

</details>

## 第20問　数の所属

A は数1と2の集合です。`mixedA` はこの二つの数の符号からなる集合です。まず元の命題の真偽を考えてから証明してください。

```lean
example : TextII.Obj.num 1 ∈ TextII.mixedA := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
数 1 を表す記号は、集合の定義で列挙された候補の一つです。よって所属が成立します。次に、1 と「1 だけからなる集合」を別々に調べると、この区別の意味が分かります。

### Lean での証明

```lean
example : TextII.Obj.num 1 ∈ TextII.mixedA := by
  simp [TextII.mixedA]
```

</details>

## 第21問　一点集合は元ではない

A の元は数の符号だけです。一点集合の符号は `num` コンストラクタで作られた対象と異なります。

```lean
example : TextII.Obj.single (TextII.Obj.num 1) ∉ TextII.mixedA := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
数 1 を表す記号と、数 1 を一点集合に入れた記号は異なります。列挙されたどの元も後者に一致しないため、この一点集合を表す記号は含まれません。

### Lean での証明

```lean
example : TextII.Obj.single (TextII.Obj.num 1) ∉ TextII.mixedA := by
  simp [TextII.mixedA]
```

</details>

## 第22問　一点集合は部分集合

一点集合は A の元ではありませんが、その唯一の元である数1は A の元です。所属と包含を区別します。

```lean
example : ({TextII.Obj.num 1} : Set TextII.Obj) ⊆ TextII.mixedA := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
一点集合の任意の元 x を取ると、x は数 1 の記号に等しくなります。1 の記号は元の集合に属するので、x も属します。この包含は一点集合の記号そのものの所属とは別の主張です。

### Lean での証明

```lean
example : ({TextII.Obj.num 1} : Set TextII.Obj) ⊆ TextII.mixedA := by
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  simp [TextII.mixedA]
```

</details>

## 第23問　空集合の包含

空集合はどの集合にも含まれます。先ほど証明した一般の定理を具体的な集合に適用します。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。

```lean
example : (∅ : Set TextII.Obj) ⊆ TextII.mixedA := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
空集合の元 x を仮定すると、空集合の定義に矛盾します。したがって、空集合に属しながら右辺に属さない反例は存在せず、包含が成り立ちます。

### Lean での証明

```lean
example : (∅ : Set TextII.Obj) ⊆ TextII.mixedA := by
  exact TextII.emptySubset TextII.mixedA
```

</details>

## 第24問　空集合は元ではない

空集合の符号は A の二つの元のどちらでもありません。前問の包含とは異なる命題です。

ここで示すのは `TextII.Obj.empty ∉ TextII.mixedA` です。

```lean
example : TextII.Obj.empty ∉ TextII.mixedA := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
空集合を表す記号は、列挙したどの候補とも一致しません。したがってその記号は元ではありません。空集合を部分集合として含むこととは両立します。

### Lean での証明

```lean
example : TextII.Obj.empty ∉ TextII.mixedA := by
  simp [TextII.mixedA]
```

</details>
