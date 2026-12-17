# 第22回　素朴な集合論の限界

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全27問。Russell の逆理と、集合形成の範囲を限る意味を説明することが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World22Supplement.lean)

## 第1問　限定された集合形成：所属条件

既にある集合 A の中から条件 P を満たす元だけを集めます。所属条件は A への所属と P の連言です。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) (x : α) : x ∈ TextII.restrictSet A P ↔ x ∈ A ∧ P x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A の中から条件 P で絞ると、残る元 x には x ∈ A と P x の両方が必要です。集合形成の範囲が前半に明示されています。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P : α → Prop) (x : α) : x ∈ TextII.restrictSet A P ↔ x ∈ A ∧ P x := by
  rfl
```

</details>

## 第2問　限定して作った集合は元の集合の部分集合

まず調べる範囲 A があり、その中で条件 P を満たす元を集めます。元が入らない理由として、A の外にいる場合と P が偽の場合を区別しましょう。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : TextII.restrictSet A P ⊆ A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
絞り込み後の元は必ず出発点の A に属しています。条件 P がどんな性質であっても、元が増えることはありません。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : TextII.restrictSet A P ⊆ A := by
  intro x hx
  exact hx.1
```

</details>

## 第3問　限定した集合に属することを証明する

まず調べる範囲 A があり、その中で条件 P を満たす元を集めます。元が入らない理由として、A の外にいる場合と P が偽の場合を区別しましょう。

所属条件の同値の逆方向を使い、二つの条件を示す目標にします。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) (x : α) (hx : x ∈ A) (hp : P x) : x ∈ TextII.restrictSet A P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
もとの集合への所属と追加の条件がそろえば、両者を組にして絞り込み後の所属を示せます。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P : α → Prop) (x : α) (hx : x ∈ A) (hp : P x) : x ∈ TextII.restrictSet A P := by
  apply (TextII.memRestrictSet A P x).mpr
  exact ⟨hx, hp⟩
```

</details>

## 第4問　具体例：2は限定した集合に属する

−3 以上 3 以下の整数から非負の元だけを取り出します。2 は元の集合に属し、さらに非負です。

```lean
example : (2 : ℤ) ∈ TextII.nonnegativeSmallInts := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2 は −3 以上 3 以下の整数で、かつ非負です。出発点の範囲と絞り込みの条件をともに満たしています。

### Lean での証明

```lean
example : (2 : ℤ) ∈ TextII.nonnegativeSmallInts := by
  change (-3 ≤ (2 : ℤ) ∧ 2 ≤ 3) ∧ 0 ≤ 2
  norm_num
```

</details>

## 第5問　具体例：−2は条件を満たさない

まず調べる範囲 A があり、その中で条件 P を満たす元を集めます。元が入らない理由として、A の外にいる場合と P が偽の場合を区別しましょう。

式を整理して `¬((-3 ≤ -2 ∧ -2 ≤ 3) ∧ 0 ≤ -2)` という形で考えてみましょう。

```lean
example : (-2 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
−2 はもとの範囲には入りますが、非負という追加条件を満たしません。どちらか一つの失敗で所属を否定できます。

### Lean での証明

```lean
example : (-2 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  change ¬ ((-3 ≤ (-2 : ℤ) ∧ -2 ≤ 3) ∧ 0 ≤ -2)
  norm_num
```

</details>

## 第6問　具体例：4は出発点の集合に属さない

まず調べる範囲 A があり、その中で条件 P を満たす元を集めます。元が入らない理由として、A の外にいる場合と P が偽の場合を区別しましょう。

式を整理して `¬((-3 ≤ 4 ∧ 4 ≤ 3) ∧ 0 ≤ 4)` という形で考えてみましょう。

```lean
example : (4 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
4 は非負でも、もとの集合の上端 3 を超えています。絞り込み条件だけでは元の範囲の外から要素を追加できません。

### Lean での証明

```lean
example : (4 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  change ¬ ((-3 ≤ (4 : ℤ) ∧ 4 ≤ 3) ∧ 0 ≤ 4)
  norm_num
```

</details>

## 第7問　型で限定された内包的記法

`Set ℤ` と書いた時点で、対象は整数に限られます。すべての集合に対する無制限な内包ではありません。

```lean
example (x : ℤ) : x ∈ TextII.allNonnegativeInts ↔ 0 ≤ x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
型を指定した内包表記では、条件を調べる対象はその型の値に限られます。今回の非負性を調べている範囲は整数全体です。

### Lean での証明

```lean
example (x : ℤ) : x ∈ TextII.allNonnegativeInts ↔ 0 ≤ x := by
  rfl
```

</details>

## 第8問　写像のグラフへの所属

関数 f のグラフを順序対の集合と見ます。どの直積の中に、何を満たす組だけを残せばよいでしょうか。

写像のグラフは直積の部分集合です。前に定義した `graphOf` を再利用します。

```lean
example {α β : Type*} (f : α → β) (x : α) : (x, f x) ∈ TextII.graphOf f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
グラフを作るときは入力と出力の組を集め、第二成分が第一成分の行き先と一致する組だけを残します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (x : α) : (x, f x) ∈ TextII.graphOf f := by
  rfl
```

</details>

## 第9問　グラフは直積の冪集合の元

写像をグラフとして扱えば、直積の冪集合から条件を満たす候補を選ぶという集合論的な構成につながります。ここでは Lean の型と既存の関数を使います。

```lean
example {α β : Type*} (f : α → β) : TextII.graphOf f ∈ Set.powerset (Set.univ : Set (α × β)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
グラフの各点は入力の型と出力の型の直積に属します。この包含を冪集合の言葉に直すと、グラフ自身が冪集合の一つの元になります。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : TextII.graphOf f ∈ Set.powerset (Set.univ : Set (α × β)) := by
  intro p hp
  exact True.intro
```

</details>

## 第10問　Russellの条件に自分自身を代入する

E x y は抽象的な所属関係です。`RussellSpec` は満たすべき条件を表すだけで、そのような R の存在を認めてはいません。

```lean
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : E R R ↔ ¬ E R R := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各対象 x についての条件に、その条件で作ったと仮定した R 自身を代入します。すると R の自己所属がその否定と同値になります。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : E R R ↔ ¬ E R R := by
  exact hR R
```

</details>

## 第11問　Russellの逆理：仮定から矛盾

ここで E x y は、同じ型の二つの対象の間の「x は y の元」を表す関係です。すべての条件から自由に集合を作れるなら、「自分自身に属さない」という条件にも使えるはずです。

途中で `E R R ↔ ¬E R R` が分かると、どの条件に使えるでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自己所属を仮定すれば条件の順方向から矛盾し、自己所属を否定すれば逆方向から自己所属が戻ります。どちらでも仮定は維持できません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  have h : E R R ↔ ¬ E R R := TextII.russellSelf E R hR
  exact TextII.cantorNotIffNot (E R R) h
```

</details>

## 第12問　Russellの条件を満たす対象は存在しない

ここで E x y は、同じ型の二つの対象の間の「x は y の元」を表す関係です。すべての条件から自由に集合を作れるなら、「自分自身に属さない」という条件にも使えるはずです。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。

```lean
example {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, TextII.RussellSpec E R := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
Russell の条件を満たす対象が一つでも存在すれば、その対象を自身に代入して矛盾が生じます。したがって存在命題全体が否定されます。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, TextII.RussellSpec E R := by
  intro h
  rcases h with ⟨R, hR⟩
  exact TextII.russellContradiction E R hR
```

</details>

## 第13問　無制限な内包からRussellの条件を得る

`Unrestricted` は条件を表す述語 P 全体を量化する教材用の高階論理による抽象化です。一階の公理図式そのものではありません。

```lean
example {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ R : U, TextII.RussellSpec E R := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
任意の条件で対象を集められると仮定すれば、「自分自身に属さない」という条件も選べます。その一例だけで Russell の条件が得られます。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ R : U, TextII.RussellSpec E R := by
  exact h (fun x => ¬ E x x)
```

</details>

## 第14問　無制限な内包原理は成立しない

この問題は本来説明問題です。ここではその答えを命題として証明します。否定すべきなのは論理そのものではなく、任意の条件から集合が存在するという仮定です。

```lean
example {U : Type*} (E : U → U → Prop) : ¬ TextII.Unrestricted E := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
無制限に集合を作れるなら、自分自身に属さないものだけを集めた R が存在する。R 自身を代入すると、R は自分自身に属するとき、かつそのときに限り自分自身に属さないことになり、矛盾する。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) : ¬ TextII.Unrestricted E := by
  intro h
  have hex : ∃ R : U, TextII.RussellSpec E R := TextII.unrestrictedGivesRussell E h
  exact TextII.noRussellObject E hex
```

</details>

## 第15問　無制限な内包を仮定すると普遍集合が得られる

ここで E x y は、同じ型の二つの対象の間の「x は y の元」を表す関係です。すべての条件から自由に集合を作れるなら、「自分自身に属さない」という条件にも使えるはずです。

すべての対象が満たす条件 x = x を選びます。

```lean
example {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ V : U, ∀ x : U, E x V := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
すべての対象で真となる条件を選ぶと、無制限な内包から全対象を元に持つ普遍集合が得られます。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ V : U, ∀ x : U, E x V := by
  rcases h (fun x => x = x) with ⟨V, hV⟩
  refine ⟨V, ?_⟩
  intro x
  exact (hV x).mpr rfl
```

</details>

## 第16問　限定されたRussellの条件

出発点 A に限定すると、R への所属は A への所属と自己所属の否定の連言になります。R の存在は `hR` を通じて仮定します。

```lean
example {U : Type*} (E : U → U → Prop) (A R x : U) (hR : TextII.BoundedRussellSpec E A R) : E x R ↔ E x A ∧ ¬ E x x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
出発点を A に限定すると、R に入るには自己所属しないことに加え、A の元であることも必要です。この追加条件が自己代入の結果を変えます。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A R x : U) (hR : TextII.BoundedRussellSpec E A R) : E x R ↔ E x A ∧ ¬ E x x := by
  exact hR x
```

</details>

## 第17問　補充演習A：R(A)はAの部分集合

A の元のうち自分自身に属さないものを集めて R とします。R 自身を代入した式には、R が A の元であるという条件が残ります。

途中で `E x A ∧ ¬E x x` が分かると、どの条件に使えるでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
R の元 x は、限定された所属条件から A の元であり、さらに自己所属しない。このうち前半を使えば、R のすべての元が A に入る。これが R が A の部分集合だという主張である。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A := by
  intro x hx
  have h : E x A ∧ ¬ E x x := (hR x).mp hx
  exact h.1
```

</details>

## 第18問　限定されたRussellの対象も自己所属しない

A の元のうち自分自身に属さないものを集めて R とします。R 自身を代入した式には、R が A の元であるという条件が残ります。

途中で `E R A ∧ ¬E R R` が分かると、どの条件に使えるでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R R := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
R が自分自身に属すると仮定すると、所属条件の後半から R は自分自身に属さないと分かります。したがって自己所属は成立しません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R R := by
  intro hRR
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  exact h.2 hRR
```

</details>

## 第19問　追加仮定の下で自己所属と否定が同値になる

R が A に属するという追加仮定 `hRA` を用いて、自己所属とその否定の同値を証明します。逆方向で `hRA` が必要になることを確認しましょう。

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) (hRA : E R A) : E R R ↔ ¬ E R R := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
さらに R ∈ A を仮定すると、条件の前半が満たされて自己所属とその否定が同値になります。矛盾を生むのはこの追加仮定です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) (hRA : E R A) : E R R ↔ ¬ E R R := by
  constructor
  intro hRR
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  exact h.2
  intro hnRR
  have h : E R A ∧ ¬ E R R := ⟨hRA, hnRR⟩
  exact (hR R).mpr h
```

</details>

## 第20問　R(A)はAの元ではない

A の元のうち自分自身に属さないものを集めて R とします。R 自身を代入した式には、R が A の元であるという条件が残ります。

途中で `E R R ↔ ¬E R R` が分かると、どの条件に使えるでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
R を A の元のうち自己所属しないものの集まりとする。R が A の元だと仮定して所属条件に R 自身を代入すると、R の自己所属とその否定が同値になる。したがって R は A の元にはなれない。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R A := by
  intro hRA
  have hi : E R R ↔ ¬ E R R := TextII.boundedRussellIff E A R hR hRA
  exact TextII.cantorNotIffNot (E R R) hi
```

</details>

## 第21問　部分集合であることと元でないことは両立する

A の元のうち自分自身に属さないものを集めて R とします。R 自身を代入した式には、R が A の元であるという条件が残ります。

ここで示すのは `TextII.ObjectSubset E R A ∧ ¬E R A` です。

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A ∧ ¬ E R A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
R のすべての元を A の中から選んだので、R は A の部分集合である。一方、R 自身が A の元なら、R に所属条件を適用して自己所属とその否定が同値になってしまう。したがって R は A の元ではない。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A ∧ ¬ E R A := by
  constructor
  exact TextII.boundedRussellSubset E A R hR
  exact TextII.boundedRussellNotMem E A R hR
```

</details>

## 第22問　具体例：空集合は空集合だけを含む集合に属する

`false` を空集合、`true` を空集合だけを含む集合に見立てます。これは二対象の関係の例であり、ZFC のモデルではありません。

```lean
example : TextII.toyMem false true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
この二対象の模型では `false` が空集合、`true` が空集合だけを含む集合を表します。唯一成立する所属関係は前者から後者への所属です。

### Lean での証明

```lean
example : TextII.toyMem false true := by
  exact ⟨rfl, rfl⟩
```

</details>

## 第23問　具体例：二つの対象に自己所属はない

空集合と、空集合だけを含む集合を二つの記号で表します。両方について E の真偽を書き出し、自己所属するものがあるかを調べてください。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。

```lean
example (x : Bool) : ¬ TextII.toyMem x x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
所属には左が `false` で右が `true` という条件が要ります。同じ値が両方を満たすことはないので、どちらの対象にも自己所属はありません。

### Lean での証明

```lean
example (x : Bool) : ¬ TextII.toyMem x x := by
  cases x <;> simp [TextII.toyMem]
```

</details>

## 第24問　具体例：R(A)=Aとなる場合

空集合と、空集合だけを含む集合を二つの記号で表します。両方について E の真偽を書き出し、自己所属するものがあるかを調べてください。

ここで示すのは `TextII.BoundedRussellSpec TextII.toyMem true true` です。

```lean
example : TextII.BoundedRussellSpec TextII.toyMem true true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`true` の唯一の元 `false` は自分自身に属しません。絞り込みで取り除かれる元がないため、R(A) は A と同じ対象になります。

### Lean での証明

```lean
example : TextII.BoundedRussellSpec TextII.toyMem true true := by
  intro x
  constructor
  intro hx
  exact ⟨hx, TextII.toyNoSelf x⟩
  intro hx
  exact hx.1
```

</details>

## 第25問　具体例：包含と非所属を同時に証明する

空集合と、空集合だけを含む集合を二つの記号で表します。両方について E の真偽を書き出し、自己所属するものがあるかを調べてください。

一般定理に具体的な関係と対象を代入します。

```lean
example : TextII.ObjectSubset TextII.toyMem true true ∧ ¬ TextII.toyMem true true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A が自分自身の部分集合であることと、A が自分自身の元でないことは両立します。前者は各元についての条件、後者は A 自体についての条件です。

### Lean での証明

```lean
example : TextII.ObjectSubset TextII.toyMem true true ∧ ¬ TextII.toyMem true true := by
  exact TextII.boundedRussellBoth TextII.toyMem true true TextII.toyBounded
```

</details>

## 第26問　補充演習B：限定された集合形成から普遍集合を否定する

`hSep` は今回必要な限定されたRussellの条件を満たす対象の存在仮定です。任意の関係 E がこの条件を満たすとは主張していません。

```lean
example {U : Type*} (E : U → U → Prop) (hSep : ∀ A : U, ∃ R : U, TextII.BoundedRussellSpec E A R) : ¬ ∃ V : U, ∀ x : U, E x V := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
すべての対象を含む V があれば、その中で自己所属しないものを集めて R を作れる。V が全対象を含むから R も V に入るはずだが、限定された Russell の議論によって R は V に入らない。よって矛盾する。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (hSep : ∀ A : U, ∃ R : U, TextII.BoundedRussellSpec E A R) : ¬ ∃ V : U, ∀ x : U, E x V := by
  intro h
  rcases h with ⟨V, hV⟩
  rcases hSep V with ⟨R, hR⟩
  have hn : ¬ E R V := TextII.boundedRussellNotMem E V R hR
  exact hn (hV R)
```

</details>

## 第27問　補充演習C：Russellの逆理を直接証明する

全対象を含む集合が存在すれば、その内部に範囲を限っても、あらゆる対象を調べられます。自分自身を含まないものだけを残すと何が起きるでしょうか。

途中で `E R R ↔ ¬E R R` が分かると、どの条件に使えるでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
仮定に R 自身を代入すると、自己所属とその否定が同値になる。自己所属を仮定して順方向を使うと矛盾し、非所属が分かる。そこで逆方向を使うと自己所属が従い、再び矛盾する。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  have hi : E R R ↔ ¬ E R R := hR R
  have hn : ¬ E R R := fun hp => (hi.mp hp) hp
  have hp : E R R := hi.mpr hn
  exact hn hp
```

</details>
