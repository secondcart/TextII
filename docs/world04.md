# 第4回　量化記号

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全25問。証人がどの変数に依存できるかを量化の順序から判断することが目標です。各問の解答は必要なときだけ開いてください。

## 第1問　任意の実数の平方は非負

全称命題は特定の数を選ぶのではなく、任意の実数について証明します。

ここで示すのは `∀ (x : ℝ), 0 ≤ x ^ 2` です。

```lean
example : ∀ x : ℝ, 0 ≤ x ^ 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
実数 x が非負なら二乗も非負です。負なら −x が正で、x² = (−x)² です。どの実数もこのいずれかなので、平方の非負性はすべての実数について成立します。

### Lean での証明

```lean
example : ∀ x : ℝ, 0 ≤ x ^ 2 := by
  intro x
  exact sq_nonneg x
```

</details>

## 第2問　全称命題を特定の元に適用する

`∀ x ∈ A, P x` は `∀ x : α, x ∈ A → P x` の略記です。`Set α` は α の元からなる集合、∈ は所属を表します。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) (h : ∀ x ∈ A, P x) (a : α) (ha : a ∈ A) : P a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
A のすべての元で P が成り立つ。特に a を代入すれば、a が A に属するなら P(a) が成り立つという含意を得る。仮定で a の所属も分かっているので結論が従う。

`exact h a ha` と一行で書くこともできます。全称命題は適用する対象と所属の証明を受け取ります。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P : α → Prop) (h : ∀ x ∈ A, P x) (a : α) (ha : a ∈ A) : P a := by
  apply h
  exact ha
```

</details>

## 第3問　平方が9になる実数を選ぶ

存在量化では任意の対象を取るのではなく、条件を満たす候補を自分で選びます。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。

```lean
example : ∃ x : ℝ, x ^ 2 = 9 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
3² = 9 が確かめられた時点で存在は証明できています。−3 も解ですが、存在だけが問われるときには解をすべて求める必要はありません。

### Lean での証明

```lean
example : ∃ x : ℝ, x ^ 2 = 9 := by
  refine ⟨3, ?_⟩
  norm_num
```

</details>

## 第4問　存在命題から条件の一部を取り出す

制限付き存在量化は所属条件と性質の連言です。仮定から証人と条件を取り出し、同じ証人を結論に使います。

```lean
example {α : Type*} (A : Set α) (P Q : α → Prop) (h : ∃ x ∈ A, P x ∧ Q x) : ∃ x ∈ A, P x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
仮定から、A に属し P と Q の両方を満たす元 x を一つ取る。この同じ元はもちろん P を満たしているので、求める存在命題の証人として x を使える。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P Q : α → Prop) (h : ∃ x ∈ A, P x ∧ Q x) : ∃ x ∈ A, P x := by
  rcases h with ⟨x, hxA, hp, hq⟩
  refine ⟨x, ?_⟩
  exact ⟨hxA, hp⟩
```

</details>

## 第5問　一意存在：2倍すると6になる実数

∃! は条件を満たす対象がただ一つ存在するという意味です。候補3の存在性と、任意の解が3に等しいという一意性を示します。

```lean
example : ∃! x : ℝ, 2 * x = 6 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
3 を二倍すると 6 なので解は実際にあります。どの解 y も 2y = 6 の両辺を 2 で割れば y = 3 です。存在と一意性は別々の主張です。

### Lean での証明

```lean
example : ∃! x : ℝ, 2 * x = 6 := by
  refine ⟨3, ?_, ?_⟩
  norm_num
  intro y hy
  linarith
```

</details>

## 第6問　制限付き全称量化：正の実数

集合 {x : ℝ | 0 < x} は正の実数全体です。全称量化では集合への所属を仮定し、そのとき条件が成り立つことを示します。

```lean
example : ∀ x ∈ ({x : ℝ | 0 < x}), 0 ≤ x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の実数の集合に入る x は 0 < x を満たすので 0 ≤ x です。制限付き全称命題では、集合の外の元に対してこの結論を要求しません。

### Lean での証明

```lean
example : ∀ x ∈ ({x : ℝ | 0 < x}), 0 ≤ x := by
  intro x hx
  change 0 < x at hx
  exact le_of_lt hx
```

</details>

## 第7問　制限付き存在量化：正で平方が4

今度は候補が集合に属することも証明する必要があります。-2も平方は4ですが正ではありません。

```lean
example : ∃ x ∈ ({x : ℝ | 0 < x}), x ^ 2 = 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2 は正で、2² = 4 です。−2 も等式は満たしますが、指定された集合には入りません。範囲を限った存在命題では、証人がその範囲に入ることも必要です。

### Lean での証明

```lean
example : ∃ x ∈ ({x : ℝ | 0 < x}), x ^ 2 = 4 := by
  refine ⟨2, ?_, ?_⟩
  change 0 < (2 : ℝ)
  norm_num
  norm_num
```

</details>

## 第8問　任意の実数より大きい実数が存在する

∀ x の後に ∃ y があるため、選ぶ y は x に依存して構いません。

ここで示すのは `∀ (x : ℝ), ∃ y, y > x` です。

```lean
example : ∀ x : ℝ, ∃ y : ℝ, y > x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x が決まった後で y = x+1 と置くと y−x = 1 > 0 です。先に選ばれた x に応じて y を選び直せることが、この量化の順序の意味です。

### Lean での証明

```lean
example : ∀ x : ℝ, ∃ y : ℝ, y > x := by
  intro x
  use x + 1
  linarith
```

</details>

## 第9問　すべての実数より大きい実数は存在しない

前問と量化順序が逆です。一つの y がすべての x より大きいと仮定し、矛盾を導きます。

途中で `y > y + 1` が分かると、どの条件に使えるでしょうか。

```lean
example : ¬ (∃ y : ℝ, ∀ x : ℝ, y > x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
候補 y がどんな数でも、x = y+1 とすれば y > x は破れます。すべての x に共通する y を先に選ぶという要求は、x ごとに y を選べる場合より強いのです。

### Lean での証明

```lean
example : ¬ (∃ y : ℝ, ∀ x : ℝ, y > x) := by
  intro h
  rcases h with ⟨y, hy⟩
  have hbad : y > y + 1 := hy (y + 1)
  linarith
```

</details>

## 第10問　全称量化どうしの交換

対象の範囲が互いに依存しない場合、同じ種類の量化記号は交換できます。P の引数順は変えません。

```lean
example {α β : Type*} (P : α → β → Prop) : (∀ x : α, ∀ y : β, P x y) ↔ (∀ y : β, ∀ x : α, P x y) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x と y の範囲はそれぞれ独立に決まっています。どちらから固定しても調べる組 (x,y) は同じです。量化の順序を替えても、P の第一引数は x のままです。

### Lean での証明

```lean
example {α β : Type*} (P : α → β → Prop) : (∀ x : α, ∀ y : β, P x y) ↔ (∀ y : β, ∀ x : α, P x y) := by
  constructor
  intro h y x
  exact h x y
  intro h x y
  exact h y x
```

</details>

## 第11問　存在量化どうしの交換

二つの証人が存在するとき、順番を変えて同じ証人を選ぶことができます。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。

```lean
example {α β : Type*} (P : α → β → Prop) : (∃ x : α, ∃ y : β, P x y) ↔ (∃ y : β, ∃ x : α, P x y) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
条件を満たす x と y があれば、最初に y を示してから x を示しても、同じ組に関する P x y が成り立ちます。逆向きも証人の提示順を入れ替えるだけです。

### Lean での証明

```lean
example {α β : Type*} (P : α → β → Prop) : (∃ x : α, ∃ y : β, P x y) ↔ (∃ y : β, ∃ x : α, P x y) := by
  constructor
  intro h
  rcases h with ⟨x, y, hp⟩
  exact ⟨y, x, hp⟩
  intro h
  rcases h with ⟨y, x, hp⟩
  exact ⟨x, y, hp⟩
```

</details>

## 第12問　全称量化の否定：反例が存在する

量化記号の否定の第一式です。左から右には古典論理の背理法を用い、反例がないと仮定して元の全称命題を導きます。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∀ x ∈ A, P x)) ↔ (∃ x ∈ A, ¬ P x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
すべての元が条件を満たすことを否定します。反例が一つもないなら集合の任意の元が条件を満たすので矛盾します。逆に反例があれば、全称命題をその元に適用して矛盾が得られます。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∀ x ∈ A, P x)) ↔ (∃ x ∈ A, ¬ P x) := by
  constructor
  intro h
  by_contra hnone
  apply h
  intro x hx
  by_contra hpx
  exact hnone ⟨x, hx, hpx⟩
  intro h hall
  rcases h with ⟨x, hx, hpx⟩
  exact hpx (hall x hx)
```

</details>

## 第13問　存在量化の否定：どの元も満たさない

量化記号の否定の第二式です。存在しないという仮定に、条件を満たす具体的な元を渡すと矛盾します。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∃ x ∈ A, P x)) ↔ (∀ x ∈ A, ¬ P x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
条件を満たす元が存在しないとします。集合内の任意の元が条件を満たすと、それ自身が証人になり矛盾します。逆にすべての元で条件が否定されるなら、存在を主張する証人は取れません。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∃ x ∈ A, P x)) ↔ (∀ x ∈ A, ¬ P x) := by
  constructor
  intro h x hx hp
  exact h ⟨x, hx, hp⟩
  intro h hex
  rcases hex with ⟨x, hx, hp⟩
  exact h x hx hp
```

</details>

## 第14問　空集合についての全称命題

空集合には元がありません。空集合に属するという仮定から矛盾が導けるため、条件 P の内容にかかわらず全称命題は真です。

```lean
example {α : Type*} (P : α → Prop) : ∀ x ∈ (∅ : Set α), P x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の元 x が空集合に入ると仮定する。空集合には元がないので、すでにこの仮定が矛盾している。したがって空集合の元で P に反する例はあり得ず、全称命題が成り立つ。

### Lean での証明

```lean
example {α : Type*} (P : α → Prop) : ∀ x ∈ (∅ : Set α), P x := by
  intro x hx
  exfalso
  change False at hx
  exact hx
```

</details>

## 第15問　空集合についての存在命題

空集合に条件を満たす元があると仮定します。所属だけで矛盾が得られます。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。

```lean
example {α : Type*} (P : α → Prop) : ¬ (∃ x ∈ (∅ : Set α), P x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
そのような元が存在すると仮定すると、証人 x は空集合に属さなければならない。これは空集合の定義に反する。P の具体的な内容を調べる必要はない。

### Lean での証明

```lean
example {α : Type*} (P : α → Prop) : ¬ (∃ x ∈ (∅ : Set α), P x) := by
  intro h
  rcases h with ⟨x, hx, hp⟩
  change False at hx
  exact hx
```

</details>

## 第16問　多重量化の否定

量化記号は外側から否定します。変数の順番と所属範囲は変えず、∀ を ∃ に、∃ を ∀ に変えます。

```lean
example {α β : Type*} (A : Set α) (B : Set β) (P : α → β → Prop) : (¬ (∀ x ∈ A, ∃ y ∈ B, P x y)) ↔ (∃ x ∈ A, ∀ y ∈ B, ¬ P x y) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A のすべての x に対して B の中で相手が見つかることを否定すると、相手の見つからない x が A に一つあります。その x では B のどの y も条件を満たしません。

### Lean での証明

```lean
example {α β : Type*} (A : Set α) (B : Set β) (P : α → β → Prop) : (¬ (∀ x ∈ A, ∃ y ∈ B, P x y)) ↔ (∃ x ∈ A, ∀ y ∈ B, ¬ P x y) := by
  rw [TextII.notBForall]
  simp only [TextII.notBExists]
```

</details>

## 第17問　任意の実数には和を0にする相手がある

量化命題の真偽を考えます。任意の x に対し、和を0にする y を選びます。

ここで示すのは `∀ (x : ℝ), ∃ y, x + y = 0` です。

```lean
example : ∀ x : ℝ, ∃ y : ℝ, x + y = 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x が決まったら y = −x を選べます。実際に x + (−x) = 0 です。足して 0 にする相手は最初の数によって変わります。

### Lean での証明

```lean
example : ∀ x : ℝ, ∃ y : ℝ, x + y = 0 := by
  intro x
  refine ⟨-x, ?_⟩
  ring
```

</details>

## 第18問　否定文を作ることと真偽の判定

前問の否定は ∃ x, ∀ y, x+y≠0 です。正しく否定した文であっても真とは限りません。その否定文が偽であることを示します。

```lean
example : ¬ (∃ x : ℝ, ∀ y : ℝ, x + y ≠ 0) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
何を足しても 0 にならない x があると仮定すると、相手として −x を選ぶこともできます。すると和が 0 になって矛盾するので、そのような x はありません。

### Lean での証明

```lean
example : ¬ (∃ x : ℝ, ∀ y : ℝ, x + y ≠ 0) := by
  intro h
  rcases h with ⟨x, hx⟩
  apply hx (-x)
  ring
```

</details>

## 第19問　型全体での全称量化の否定

章末演習の準備です。第12問の所属条件がない場合を証明します。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。

```lean
example {α : Type*} (P : α → Prop) : (¬ (∀ x : α, P x)) ↔ (∃ x : α, ¬ P x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
反例が存在すれば、全称命題をその反例に適用して矛盾を得ます。逆に反例がないと仮定すれば、どの対象についても条件を否定できず、古典論理により全称命題が成り立ちます。

### Lean での証明

```lean
example {α : Type*} (P : α → Prop) : (¬ (∀ x : α, P x)) ↔ (∃ x : α, ¬ P x) := by
  constructor
  intro h
  by_contra hnone
  apply h
  intro x
  by_contra hx
  exact hnone ⟨x, hx⟩
  intro h hall
  rcases h with ⟨x, hx⟩
  exact hx (hall x)
```

</details>

## 第20問　型全体での存在量化の否定

第13問から所属条件を除いた形です。後で多重量化の否定に使います。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。

```lean
example {α : Type*} (P : α → Prop) : (¬ (∃ x : α, P x)) ↔ (∀ x : α, ¬ P x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
条件を満たす対象が存在しなければ、どの対象についてもその条件は偽です。逆に、すべての対象について条件が偽なら、条件を満たす証人が存在するという仮定から矛盾が得られます。

### Lean での証明

```lean
example {α : Type*} (P : α → Prop) : (¬ (∃ x : α, P x)) ↔ (∀ x : α, ¬ P x) := by
  constructor
  intro h x hx
  exact h ⟨x, hx⟩
  intro h hex
  rcases hex with ⟨x, hx⟩
  exact h x hx
```

</details>

## 第21問　実数の平方の命題を否定する

否定文を作る演習です。平方が負になる実数を実際に探す問題ではありません。

式を整理して `(∃ x, ¬0 ≤ x ^ 2) ↔ ∃ x, x ^ 2 < 0` という形で考えてみましょう。

```lean
example : (¬ (∀ x : ℝ, 0 ≤ x ^ 2)) ↔ (∃ x : ℝ, x ^ 2 < 0) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
「すべての x で 0 ≤ x²」の否定は「ある x で 0 ≤ x² が成り立たない」です。実数の順序により後者の条件は x² < 0 と同値です。ここで示したのは二つの文の同値で、実際には両方とも偽です。

### Lean での証明

```lean
example : (¬ (∀ x : ℝ, 0 ≤ x ^ 2)) ↔ (∃ x : ℝ, x ^ 2 < 0) := by
  rw [TextII.notAll]
  simp only [not_le]
```

</details>

## 第22問　自然数の最大元の否定

自然数は1,2,…です。Leanの ℕ は0を含むため、`TextII.PosNat := {n : ℕ // 0 < n}` を使います。`n.val` は自然数の値です。

```lean
example : (¬ (∃ n : TextII.PosNat, ∀ m : TextII.PosNat, m.val ≤ n.val)) ↔ (∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
最大元があるとは「ある n がどの m 以上でもある」ということです。否定を順に内側へ移すと「どの n に対しても n を超える m がある」となります。m は n に応じて選べます。

### Lean での証明

```lean
example : (¬ (∃ n : TextII.PosNat, ∀ m : TextII.PosNat, m.val ≤ n.val)) ↔ (∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val) := by
  rw [TextII.notExists]
  simp only [TextII.notAll, not_le]
```

</details>

## 第23問　発展：自然数には最大元がない

第22問で作った否定文は真です。正の自然数は値と正である証明の組なので、n+1 を選ぶには正であることも示します。

```lean
example : ∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の自然数 n から n+1 を作ると、それも正で n より大きいので n は最大になれません。Lean では、候補が正である証明は候補自身に含め、n より大きい証明をその外に添えます。

### Lean での証明

```lean
example : ∀ n : TextII.PosNat, ∃ m : TextII.PosNat, m.val > n.val := by
  intro n
  have hm : 0 < n.val + 1 := Nat.zero_lt_succ n.val
  refine ⟨⟨n.val + 1, hm⟩, ?_⟩
  change n.val + 1 > n.val
  omega
```

</details>

## 第24問　否定の自動変形：push Not

量化の否定法則を理解した後で、自動化を試します。Mathlibの新しい記法 `push Not` を使い、仮定の否定を内側へ移します。

```lean
example {α : Type*} (P : α → Prop) (h : ¬ (∀ x : α, P x)) : ∃ x : α, ¬ P x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自動化は変形を実行する手段です。なぜその変形が正しいかは第19問で確認済みです。

### Lean での証明

```lean
example {α : Type*} (P : α → Prop) (h : ¬ (∀ x : α, P x)) : ∃ x : α, ¬ P x := by
  push Not at h
  exact h
```

</details>

## 第25問　実数列の収束条件を否定する

総仕上げです。a は正の自然数で添字付けされた実数列、L は極限候補です。収束条件を否定すると、ある正の ε に対し、どの N に対しても N 以降に ε 以上離れた項が存在します。まずは量化の否定と前回の含意の否定を組み合わせます。

```lean
example (a : TextII.PosNat → ℝ) (L : ℝ) :
    (¬ (∀ ε : ℝ, 0 < ε → ∃ N : TextII.PosNat,
      ∀ n : TextII.PosNat, n.val ≥ N.val → |a n - L| < ε)) ↔
    (∃ ε : ℝ, 0 < ε ∧ ∀ N : TextII.PosNat,
      ∃ n : TextII.PosNat, n.val ≥ N.val ∧ |a n - L| ≥ ε) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
収束条件を否定すると、ある正の ε について、条件を満たす開始番号 N が一つもありません。したがってどの N に対しても n ≥ N で誤差が ε 以上になる項があります。逆にこのような ε があるのに収束すると仮定すると、その ε に対して収束が保証する N 以降で、誤差が ε 未満かつ ε 以上の項ができて矛盾します。

### Lean での証明

```lean
example (a : TextII.PosNat → ℝ) (L : ℝ) :
    (¬ (∀ ε : ℝ, 0 < ε → ∃ N : TextII.PosNat,
      ∀ n : TextII.PosNat, n.val ≥ N.val → |a n - L| < ε)) ↔
    (∃ ε : ℝ, 0 < ε ∧ ∀ N : TextII.PosNat,
      ∃ n : TextII.PosNat, n.val ≥ N.val ∧ |a n - L| ≥ ε) := by
  constructor
  intro h
  rcases (TextII.notAll _).mp h with ⟨ε, hε⟩
  rcases (TextII.negImp _ _).mp hε with ⟨hpos, hN⟩
  refine ⟨ε, hpos, ?_⟩
  intro N
  have hn := (TextII.notExists _).mp hN N
  rcases (TextII.notAll _).mp hn with ⟨n, hn'⟩
  rcases (TextII.negImp _ _).mp hn' with ⟨hge, hbad⟩
  exact ⟨n, hge, (not_lt).mp hbad⟩
  intro h hconv
  rcases h with ⟨ε, hpos, hfail⟩
  rcases hconv ε hpos with ⟨N, hN⟩
  rcases hfail N with ⟨n, hge, hbad⟩
  exact (not_lt.mpr hbad) (hN n hge)
```

</details>
