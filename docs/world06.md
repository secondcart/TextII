# 第6回　集合と要素

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

`A = {1, 2}` のとき、「1 は A の元である」と「{1} は A の部分集合である」は、どうつながっているでしょうか。

全24問。所属・包含・集合の等号を論理式に直すことが目標です。第12・19・24問には、模範解答とは別に開ける紙の課題の解答例があります。

[補助教材](../Test/World06Supplement.lean) では、型の確認、一点集合への所属の別解、因数分解による不等式の証明、符号の等式の矛盾などを Lean で確かめられます。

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

第5問では、元を書く順番を変えても同じ集合になりました。同じ元を二度書いた場合はどうでしょうか。外延性を使い、所属条件に現れる選言を比べます。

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

部分集合は制限付き全称量化です。左辺の包含を仮定 `h` とすると、元 `x` は所属の証明 `hx : x ∈ A` から Lean が読み取れるため、`h hx` と渡します。右辺の全称命題を仮定 `h` とした場合には、元を先に指定して `h x hx` と渡します。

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

A の任意の元は B に属し、B の任意の元は C に属します。第5回第9問で学んだ前件肯定を二回使います。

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

第10問の同値のうち、両向きの包含から等号を導く向きだけを使うときは、どの仮定を渡せばよいでしょうか。Mathlib の `Set.Subset.antisymm` で確かめます。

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

### 紙の証明
x² < 4 なら x ≤ −2 と x ≥ 2 はともに不可能なので −2 < x < 2 です。Lean ではこの二つの可能性を排除するために `by_contra` を2回使いました。ここでは実数の順序について排中律による背理法を使っています。逆にこの区間では 2−x と 2+x がともに正で、積 4−x² も正です。この向きは二つの正の差から直接示せます。等号になる二つの端点は含まれません。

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

### 紙で考える課題

任意の実数 x について、`x ^ 2 < 4` と `-2 < x ∧ x < 2` が同値であることを紙で証明しましょう。因数分解 $(2-x)(2+x)=4-x^2$ を利用し、積が正のときに二つの因数がともに負になる可能性も調べてください。端点で何が起きるかも確かめましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

任意の実数 $x$ について、`x ^ 2 < 4` は $4-x^2>0$ と同値です。

$$
4-x^2=(2-x)(2+x).
$$

- $x^2<4$ とします。右辺の積が正なので、二つの因数はともに正であるか、ともに負です。ともに負なら $2-x<0$ から $x>2$、$2+x<0$ から $x<-2$ となり矛盾します。したがって両方が正で、$-2<x<2$ が従います。
- 逆に $-2<x<2$ とします。$2-x>0$ と $2+x>0$ が得られるので、積も正です。よって $4-x^2>0$、すなわち $x^2<4$ です。

$x=-2$ または $x=2$ のときは積が 0 になり、$x^2=4$ です。どちらの端点も含まれません。[補助教材](../Test/World06Supplement.lean) では、第12問と同じ同値を因数分解から証明しています。

</details>

## 第13問　空集合は任意の集合の部分集合

空集合は、どんな集合 A にも含まれるのでしょうか。第4回第14問の「空集合のすべての元」を、今度は `x ∈ A` という条件で考えます。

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

整数を元とする集合 `Set ℤ` と、集合を元とする `Set (Set ℤ)` は別の型です。例えば `({1} : Set ℤ) ∈ ({1, 2} : Set ℤ)` は型エラーです。右側が要求する元は整数ですが、左側は整数の集合だからです。一方、今回の右側は集合を元に持つので、左側を元として比較できます。

第5問で学んだ `Set.mem_singleton_iff` が表すように、一点集合への所属は唯一の元との等号です。まずその等号をゴールに表示させましょう。

```lean
example : ({1} : Set ℤ) ∈ ({{1}} : Set (Set ℤ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
外側の集合の唯一の元は、1 だけを含む集合です。`change` で所属を二つの集合の等号に直し、`rfl` で証明しました。`rw [Set.mem_singleton_iff]` を使っても、書き換えた等号が反射的なのでその一手で証明できます。

所属の左側にどの型の対象を置けるかは、右側の集合の元の型で決まります。型の正しい命題が偽である場合には否定の証明を作れます。型エラーの場合は命題を作る段階で型を直す必要があります。

### Lean での証明

```lean
example : ({1} : Set ℤ) ∈ ({{1}} : Set (Set ℤ)) := by
  change ({1} : Set ℤ) = {1}
  rfl
```

</details>

## 第16問　混合集合：数の符号の所属

C は数 1 と一点集合 {1} を元に持ちます。Lean では元の型を統一するため、数・一点集合・空集合の符号を `TextII.Obj` という型にまとめます。

- `TextII.Obj.num n` は整数 n の符号です。
- `TextII.Obj.single x` は符号 x を一つだけ含む一点集合の符号です。
- 空集合は `TextII.Obj.empty` と書きます。数 0 の符号 `TextII.Obj.num 0` と区別しましょう。

このゲームでは包む順序が分かるように、`TextII.Obj.single x` を前置の形で表示します。通常の Lean では `x.single` と表示されることもあります。`(TextII.Obj.num 1).single.single` は `TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1))` と同じ符号で、数 1 の符号を内側から二重に包んだものです。

`TextII.mixedC` は `TextII.Obj.num 1` と `TextII.Obj.single (TextII.Obj.num 1)` の集合です。`Obj` はこの区別を練習するための簡易的な型です。一般の集合論を実装した型ではありません。

第1問と同じように、所属を列挙された候補との等号に直してから選言を証明します。

```lean
example : TextII.Obj.num 1 ∈ TextII.mixedC := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`TextII.mixedC` に列挙した一方は数 1 の符号です。もう一方は数 1 を一重に包んだ符号で、二つは異なる対象です。`unfold` で集合の定義を開き、二つの所属の定理を `rw` で使うと、どの候補と等しいかを表す選言になります。今回は左側の等号を証明しました。

### Lean での証明

```lean
example : TextII.Obj.num 1 ∈ TextII.mixedC := by
  unfold TextII.mixedC
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  left
  rfl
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
数 1 を一重に包んだ符号は `TextII.mixedC` の第二の元です。数そのものと一点集合の符号を区別し、表示された選言の右側の等号を証明しました。

### Lean での証明

```lean
example : TextII.Obj.single (TextII.Obj.num 1) ∈ TextII.mixedC := by
  unfold TextII.mixedC
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  right
  rfl
```

</details>

## 第18問　混合集合：二重の一点集合は元ではない

二重の一点集合の符号は `TextII.mixedC` の二つの元のどちらとも異なります。`Obj` の異なるコンストラクタは等しくなく、`single` 同士の等号は中身の等号に帰着します。第5回第18問で使った `cases` は、等式の仮定にも使えます。等式がこれらの性質と矛盾する場合、`cases h` でその枝を閉じられます。

```lean
example : TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1)) ∉ TextII.mixedC := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`TextII.mixedC` に挙げた元は `TextII.Obj.num 1` と `TextII.Obj.single (TextII.Obj.num 1)` です。二重の一点集合の符号は前者と外側のコンストラクタが異なります。後者との等号を仮定しても、外側の `single` を取り除くと、一重の一点集合の符号と数の符号が等しいことになり矛盾します。Lean の `cases` はこれらの等号から矛盾する枝を処理します。

### Lean での証明

```lean
example : TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1)) ∉ TextII.mixedC := by
  unfold TextII.mixedC
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  intro h
  rcases h with h1 | h2
  cases h1
  cases h2
```

</details>

## 第19問　混合集合：二重の一点集合に対応する部分集合

第18問では {{1}} そのものを表す二重の一点集合の符号を調べました。今回は、`Set TextII.Obj` 型の一点集合を左辺に置きます。その唯一の元は `TextII.Obj.single (TextII.Obj.num 1)` です。包含では左の集合の各元が右にも属するかを調べます。

```lean
example : ({TextII.Obj.single (TextII.Obj.num 1)} : Set TextII.Obj) ⊆ TextII.mixedC := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
左の集合の唯一の元は一重に包んだ 1 の符号で、これは第17問で示したように `TextII.mixedC` の元です。したがって包含が成り立ちます。左の集合 {{1}} を表す二重の符号 `TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1))` は、第18問のとおり `TextII.mixedC` の元ではありません。

### Lean での証明

```lean
example : ({TextII.Obj.single (TextII.Obj.num 1)} : Set TextII.Obj) ⊆ TextII.mixedC := by
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  unfold TextII.mixedC
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  right
  rfl
```

</details>

### 紙で考える課題

C = {1, {1}} とします。第18問の {{1}} ∉ C と第19問の {{1}} ⊆ C が両立する理由を説明してください。それぞれ何を C の元かどうか調べていますか。Lean の `Obj` の符号と実際の集合の対応も考えてみましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

C = {1, {1}} の元は 1 と {1} の二つです。

- **所属**　{{1}} ∈ C は、二重の一点集合 {{1}} という対象が C の元であることを主張します。{{1}} は 1 とも {1} とも異なるので偽です。
- **包含**　{{1}} ⊆ C は、{{1}} に属するすべての元が C に属することを主張します。{{1}} の唯一の元は {1} であり、{1} ∈ C は真です。したがってこの包含は真です。

Lean の第18問では、二重の一点集合自体を `TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1))` と符号化して所属を調べています。第19問では `({TextII.Obj.single (TextII.Obj.num 1)} : Set TextII.Obj)` を左辺に置き、その唯一の元の所属を証明しています。第18問と第19問は同時に成り立ちます。

</details>

## 第20問　数の所属

A は数 1 と 2 の集合です。`TextII.mixedA` はこの二つの数の符号からなる集合です。まず元の命題の真偽を考えてください。第16・17問の方法で、元がどの候補に一致するか説明しましょう。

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
  unfold TextII.mixedA
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  left
  rfl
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
  unfold TextII.mixedA
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  intro h
  rcases h with h1 | h2
  cases h1
  cases h2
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
一点集合の任意の元 x を取ると、x は数 1 の符号に等しくなります。1 の記号は第20問で示したように元の集合に属するので、x も属します。一点集合を表す符号そのものが元になるかどうかは、第21問で調べました。

### Lean での証明

```lean
example : ({TextII.Obj.num 1} : Set TextII.Obj) ⊆ TextII.mixedA := by
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  unfold TextII.mixedA
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  left
  rfl
```

</details>

## 第23問　空集合の包含

空集合はどの集合にも含まれます。第13問で証明した一般の定理を具体的な集合に適用します。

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

空集合の符号は、空集合そのものを一つの対象として扱うための符号です。第23問の包含と比べながら、A の二つの元に一致する候補があるか確かめましょう。

```lean
example : TextII.Obj.empty ∉ TextII.mixedA := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
空集合を表す記号は、列挙したどの候補とも一致しません。したがってその記号は集合 A の元ではありません。空集合には元がないので、空集合が A の部分集合であることとは両立します。

### Lean での証明

```lean
example : TextII.Obj.empty ∉ TextII.mixedA := by
  unfold TextII.mixedA
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  intro h
  rcases h with h1 | h2
  cases h1
  cases h2
```

### 第6回のまとめ

#### 所属と包含を読み分ける
`x ∈ A` は一つの対象が A の元かどうかを表し、`B ⊆ A` は B のすべての元が A に入ることを表します。`A = {1, 2}` なら `1 ∈ A` なので、1 だけを元とする `{1}` は A の部分集合です。第18・19問と第21・22問では、一点集合が元であるという主張と、部分集合であるという主張の真偽が異なりました。数、一点集合、空集合の符号を使うと、その違いを明確にできます。

#### 集合の等号と空集合
第5・6・10〜12問で使ったように、任意の元について所属が同値であることを示す外延性、または双方向の包含から集合の等号を証明できます。第13問で確かめたように、空集合には元がないので、どの集合にも含まれます。第23・24問では空集合の包含が成り立っても、空集合そのものが右側の元になるとは限らないことを学びました。

#### 背理法と排中律

第12問で `x ^ 2 < 4` から `-2 < x` と `x < 2` を導くときは、`by_contra` でそれぞれの否定を仮定し、実数の大小に関する排中律を使いました。逆向きは、二つの正の数の積が正になることから直接示せます。第13問の空集合の包含も、空集合に属するという仮定から矛盾を得るだけなので、排中律は要りません。

次の第7回「集合演算」では、元の所属条件を使って集合の和・共通部分・補集合を調べます。

</details>

### 紙で考える課題

A = {1, 2} とします。1 ∈ A、{1} ∈ A、{1} ⊆ A、∅ ⊆ A、∅ ∈ A の真偽を表にして、理由を書きましょう。ここでは数と集合を区別して扱う通常の数学の集合を考えます。Lean で対応する主張を書くときは第20〜24問のように `Obj` の符号と `Set TextII.Obj` を使い分けます。

<details>
<summary>紙の課題の解答例を開く</summary>

| 主張 | 真偽 | 理由 |
| --- | --- | --- |
| `1 ∈ A` | 真 | 1 は A の元の一つです。 |
| `{1} ∈ A` | 偽 | A の元は 1 と 2 の二つです。一点集合 {1} はどちらの数とも異なります。 |
| `{1} ⊆ A` | 真 | 左辺の唯一の元である 1 は A に属します。 |
| `∅ ⊆ A` | 真 | 空集合は元を持たず、包含の反例となる元は存在しません。 |
| `∅ ∈ A` | 偽 | 空集合という対象は A の二つの元のいずれでもありません。 |

第20〜24問で述べた主張に順番に対応しています。Lean では、例えば `TextII.Obj.single (TextII.Obj.num 1) ∈ TextII.mixedA` は第21問で否定した所属の命題です。包含では左を `({TextII.Obj.num 1} : Set TextII.Obj)` と書きます。第23問で使った `(∅ : Set TextII.Obj)` は本当に元を持たない集合であり、第24問で使った `TextII.Obj.empty` は空集合を表す一つの符号です。

</details>
