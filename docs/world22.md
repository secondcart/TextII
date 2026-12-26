# 第22回　素朴な集合論の限界

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全27問。どんな条件でも、それを満たすものを一つの集合にまとめられるでしょうか。[第21回](world21.md) の対角線論法を手がかりに、範囲を決めてから条件で絞る意味を調べます。

第12・21・26問には紙で考える課題があります。各問の模範解答と紙の課題の解答例は、別々に開けます。[補助教材](../Test/World22Supplement.lean) では、床屋の規則、所属を表す小さな模型、Cantor の定理への応用を Lean で試せます。

通常の Lean で模範解答を試すときは、ファイルの冒頭に次の二行を置いてください。

```lean
import Game.Topics.NaiveSetTheory
open Set
```

## 第1問　集合を条件で絞るときの所属

出席者のうち、レポートを提出した人だけを集めます。提出した人は全員、この集まりに入るでしょうか。

出席者の集合を `A : Set α`、提出したという条件を `P : α → Prop` とします。`TextII.restrictSet A P` は `{x | x ∈ A ∧ P x}` を表します。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) (x : α) : x ∈ TextII.restrictSet A P ↔ x ∈ A ∧ P x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
欠席して提出した人は入りません。`x ∈ A` は調べる範囲を決め、`P x` はその中から誰を残すかを決めます。両方を満たすことを連言で表しました。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P : α → Prop) (x : α) : x ∈ TextII.restrictSet A P ↔ x ∈ A ∧ P x := by
  rfl
```

</details>

## 第2問　絞った後の集合は元の集合に含まれる

第1問で提出の条件を別の条件に変えると、出席者以外の人が加わることはあるでしょうか。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : TextII.restrictSet A P ⊆ A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`hx.1` は `x ∈ A` の証明です。`P x` の内容には触れず、どんな条件で絞っても `A` の部分集合になると分かりました。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P : α → Prop) : TextII.restrictSet A P ⊆ A := by
  intro x hx
  exact hx.1
```

</details>

## 第3問　二つの条件から所属を示す

第2問では絞った後の集合から出発しました。今度は `hx : x ∈ A` と `hp : P x` を使って、`x` が絞り込みで残ることをどう示しますか。

```lean
example {α : Type*} (A : Set α) (P : α → Prop) (x : α) (hx : x ∈ A) (hp : P x) : x ∈ TextII.restrictSet A P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`TextII.memRestrictSet A P x` の `.mpr` は右辺から左辺へ進みます。二つの仮定を `⟨hx, hp⟩` と組にすると、そのまま渡せます。

### Lean での証明

```lean
example {α : Type*} (A : Set α) (P : α → Prop) (x : α) (hx : x ∈ A) (hp : P x) : x ∈ TextII.restrictSet A P := by
  apply (TextII.memRestrictSet A P x).mpr
  exact ⟨hx, hp⟩
```

</details>

## 第4問　整数の例　2 は絞った後も残るか

−3 以上 3 以下の整数を集めた `TextII.smallInts` から、非負のものだけを残します。2 を調べるには、大小関係をいくつ確かめればよいでしょうか。

```lean
example : (2 : ℤ) ∈ TextII.nonnegativeSmallInts := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`-3 ≤ 2` と `2 ≤ 3` が元の範囲への所属を、`0 ≤ 2` が追加の条件を表します。三つとも成り立つので 2 は残ります。

### Lean での証明

```lean
example : (2 : ℤ) ∈ TextII.nonnegativeSmallInts := by
  change (-3 ≤ (2 : ℤ) ∧ 2 ≤ 3) ∧ 0 ≤ 2
  norm_num
```

</details>

## 第5問　整数の例　−2 が残らない理由

第4問の 2 の符号を変えます。−2 で成り立たなくなるのは、範囲の条件と追加の条件のどちらでしょうか。

```lean
example : (-2 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
−2 は −3 以上 3 以下です。しかし `0 ≤ -2` が偽なので、二条件を同時に満たすことはできません。

### Lean での証明

```lean
example : (-2 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  change ¬ ((-3 ≤ (-2 : ℤ) ∧ -2 ≤ 3) ∧ 0 ≤ -2)
  norm_num
```

</details>

## 第6問　整数の例　4 が残らない理由

4 は第5問の −2 と同じ理由で除かれるでしょうか。非負の条件だけで判断できるか考えてみましょう。

```lean
example : (4 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
4 は非負ですが、上端の 3 を超えます。第5問とは違って、絞り込む前から範囲の外にいました。

### Lean での証明

```lean
example : (4 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  change ¬ ((-3 ≤ (4 : ℤ) ∧ 4 ≤ 3) ∧ 0 ≤ 4)
  norm_num
```

</details>

## 第7問　型が決める範囲　非負整数全体

上端の 3 を外して `{x : ℤ | 0 ≤ x}` と書くと、第6問の 4 は入ります。では、正の数である 1/2 も候補でしょうか。

```lean
example (x : ℤ) : x ∈ TextII.allNonnegativeInts ↔ 0 ≤ x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1/2 は整数ではありません。`Set ℤ` では整数についてだけ所属を問えます。範囲を示す `x ∈ A` が式に現れないときも、変数の型が候補を決めています。

### Lean での証明

```lean
example (x : ℤ) : x ∈ TextII.allNonnegativeInts ↔ 0 ≤ x := by
  rfl
```

</details>

## 第8問　写像のグラフに入る組

第13回の写像のグラフを、型で範囲を決める例として読み直します。`f : α → β` に対して、直積型 `α × β` のどんな組を残しましたか。

```lean
example {α β : Type*} (f : α → β) (x : α) : (x, f x) ∈ TextII.graphOf f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
組 `(x, y)` がグラフに入る条件は `f x = y` です。`y` として `f x` を入れると同じ値どうしの等式になります。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (x : α) : (x, f x) ∈ TextII.graphOf f := by
  rfl
```

</details>

## 第9問　グラフそのものはどの冪集合の元か

第8問ではグラフ上の一点を見ました。グラフ全体を一つの元として見ると、直積型の全体集合の冪集合に入るのはなぜでしょうか。

```lean
example {α β : Type*} (f : α → β) : TextII.graphOf f ∈ Set.powerset (Set.univ : Set (α × β)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Set.mem_univ p` は、直積型のどの組にも使えます。グラフの方程式を証明する仮定 `hp` は不要です。ここではグラフが直積の部分集合であることだけを使いました。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : TextII.graphOf f ∈ Set.powerset (Set.univ : Set (α × β)) := by
  intro p hp
  exact Set.mem_univ p
```

</details>

## 第10問　Russell の条件に R 自身を代入する

「自分自身に属さないもの」を集めた対象 `R` があるとしたら、`R` 自身はどうなるでしょうか。

ここからは `E : U → U → Prop` を使い、`E x y` を「`x` は `y` の元」と読みます。両方が同じ型 `U` なので、`E x x` と書けます。`TextII.RussellSpec E R` は `∀ x, E x R ↔ ¬ E x x` という条件を表すだけで、`R` の存在は保証しません。

```lean
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : E R R ↔ ¬ E R R := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`hR R` の左辺は `E R R`、右辺は `¬ E R R` です。仮定からこの同値を取り出すのに、自己所属が真か偽かを決める必要はありません。排中律は使いません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : E R R ↔ ¬ E R R := by
  exact hR R
```

</details>

## 第11問　自己所属の同値から矛盾を導く

第10問の同値は、第21回第5問で否定した `P ↔ ¬ P` と同じ形です。ここでの `P` は何ですか。

```lean
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
同値の順方向から、自己所属を仮定するとその否定も得られます。これで自己所属を否定できます。逆方向はその否定から自己所属を返すので矛盾します。順に二つの向きを使えば、排中律は要りません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  have h : E R R ↔ ¬ E R R := TextII.russellSelf E R hR
  exact TextII.cantorNotIffNot (E R R) h
```

</details>

## 第12問　Russell の条件を満たす対象は存在しない

第11問は、候補 `R` とその性質を受け取る形でした。「そんな対象が一つでもある」という仮定から、この二つをどう取り出しますか。

```lean
example {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, TextII.RussellSpec E R := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`R` の選び方によらず、`hR R` から同じ矛盾が生じます。したがって存在を仮定すれば `False` が得られます。ここでも排中律は使いません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, TextII.RussellSpec E R := by
  intro h
  rcases h with ⟨R, hR⟩
  exact TextII.russellContradiction E R hR
```

</details>

### 紙で考える課題

村人の一人である床屋は、自分でひげを剃らない村人全員のひげを剃り、自分で剃る村人のひげは剃らないとします。

`E x y` を「`y` が `x` のひげを剃る」と読み、床屋を `b` として規則を同値で書いてください。床屋自身に適用し、排中律を使わずに矛盾を導きましょう。「全員」の条件を外して片方向だけにしたら、同じ矛盾は出ますか。

<details>
<summary>紙の課題の解答例を開く</summary>

**床屋もこの村の一員なので、規則の対象に含まれます。**

村人全体を $U$ とし、`E x y` では剃ってもらう人を先に、剃る人を後に書きます。床屋を $b$ とすると、規則は次の二方向を合わせたものです。

| 村の規則 | 論理式 |
| --- | --- |
| 床屋が剃る相手は、自分では剃りません。 | `E x b → ¬ E x x` |
| 自分で剃らない人は、全員床屋が剃ります。 | `¬ E x x → E x b` |

したがって `∀ x : U, E x b ↔ ¬ E x x` です。`x` に `b` を入れ、`P` を `E b b` とおくと `P ↔ ¬ P` を得ます。

1. 床屋が自分のひげを剃ると仮定します。表の上の規則によれば自分で剃らないことになり、矛盾します。ここまでで `¬ P` を証明しました。
2. 表の下の規則に、いま証明した `¬ P` を渡します。床屋は自分のひげを剃ることになり、`P` と `¬ P` がそろって矛盾します。

二つ目の推論は一つ目の結論を使っています。最初に `P ∨ ¬ P` と場合分けする必要はなく、排中律を使いません。

**「だけ」と「全員」の違いも確かめましょう。** 上の規則だけなら、床屋が誰のひげも剃らない場合に成り立ちます。床屋が自分で剃らないと分かっても、そこから自分を剃るとは言えません。補助教材の `noVillageBarber` と `shavesNobody` がこの違いを示しています。

</details>

## 第13問　無制限な内包に Russell の条件を使う

第12問で存在を否定した対象まで、どんな原理を仮定すると作れてしまうでしょうか。

`TextII.Unrestricted E` は、任意の述語 `P : U → Prop` に対して `∀ x, E x R ↔ P x` を満たす対象 `R` があるという仮定です。述語全体を量化した教材用の高階の表現です。一階の公理図式そのものではありません。

```lean
example {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ R : U, TextII.RussellSpec E R := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`fun x => ¬ E x x` は各 `x` に命題を対応させる関数です。この条件を指定すると、仮定 `h` が返す存在命題は、ちょうど Russell の条件を満たす対象の存在です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ R : U, TextII.RussellSpec E R := by
  exact h (fun x => ¬ E x x)
```

</details>

## 第14問　無制限な内包が破綻する理由

第12問と第13問では、同じ存在命題がどんな役割を果たしましたか。この二つの結果をつないで、どの仮定を退けるべきかを確かめましょう。

```lean
example {U : Type*} (E : U → U → Prop) : ¬ TextII.Unrestricted E := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
どんな条件でも、それを満たす対象をすべて集められると仮定します。すると「自分自身に属さない」という条件を満たすものを集めた対象が存在します。これは第12問に反します。したがって無制限な内包は成り立ちません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) : ¬ TextII.Unrestricted E := by
  intro h
  have hex : ∃ R : U, TextII.RussellSpec E R := TextII.unrestrictedGivesRussell E h
  exact TextII.noRussellObject E hex
```

</details>

## 第15問　すべての対象を含む普遍集合

第14問で退けた仮定から、別の帰結をたどってみます。どんな条件を指定すれば、一つも取りこぼさずにすべての対象を集められますか。

ここでは仮定から条件を一つ選ぶ手順を追います。普遍集合の存在だけを検討するのは第26問です。

```lean
example {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ V : U, ∀ x : U, E x V := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x = x` はどの対象についても成り立ちます。仮定 `h` がこの条件を表す対象 `V` を与えるなら、`V` はすべての対象を含みます。これは無制限な内包を仮定したときの帰結です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ V : U, ∀ x : U, E x V := by
  rcases h (fun x => x = x) with ⟨V, hV⟩
  refine ⟨V, ?_⟩
  intro x
  exact (hV x).mpr rfl
```

</details>

## 第16問　範囲を A に限った Russell の条件

第10問で調べた範囲を、すでにある `A` の元だけに限ると、どんな条件が一つ増えますか。

`TextII.BoundedRussellSpec E A R` は `∀ x, E x R ↔ E x A ∧ ¬ E x x` を表します。この条件を満たす対象をここでは `R(A)` と書きます。`R` の存在や一意性は定義からは従いません。

```lean
example {U : Type*} (E : U → U → Prop) (A R x : U) (hR : TextII.BoundedRussellSpec E A R) : E x R ↔ E x A ∧ ¬ E x x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x` を残すには、`x` が `A` に属し、自分自身には属さないことが必要です。`x = R` としたときにも、右辺には `E R A` が残ります。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A R x : U) (hR : TextII.BoundedRussellSpec E A R) : E x R ↔ E x A ∧ ¬ E x x := by
  exact hR x
```

</details>

## 第17問　R(A) は A の部分集合

第2問では、絞り込むと元が増えないことを示しました。所属を `E` で表した場合にも、同じ議論ができますか。

`TextII.ObjectSubset E R A` は `∀ x, E x R → E x A` の略です。

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`R` の元 `x` を任意に取ります。限定された条件から、`x` は `A` に属し、かつ自分自身には属しません。前半を使うと、`R` のどの元も `A` に属すると分かります。これが `R ⊆ A` です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A := by
  intro x hx
  have h : E x A ∧ ¬ E x x := (hR x).mp hx
  exact h.1
```

</details>

## 第18問　R(A) は自分自身に属するか

第17問で使わなかった連言の後半に注目しましょう。`R` 自身が `R` に入るとしたら、後半は何を意味しますか。

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R R := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`R ∈ R` から `R ∈ A ∧ R ∉ R` が従います。後半が仮定に反するので `R ∉ R` です。同値の順方向だけで示せました。排中律は使いません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R R := by
  intro hRR
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  exact h.2 hRR
```

</details>

## 第19問　R が A に属すると仮定したら

第18問で `R ∉ R` が分かりました。ここから逆に `R ∈ R` を導くには、どんな条件が足りませんか。

`hRA : E R A` を追加します。同値のどちらの向きで、この仮定を使うかに注目してください。

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) (hRA : E R A) : E R R ↔ ¬ E R R := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`R ∈ R` から `R ∉ R` へは第18問と同じ推論で進めます。逆向きでは `R ∈ A` と `R ∉ R` を組にして、限定条件から `R ∈ R` を得ます。二方向を別々に証明したので、排中律は不要です。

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

## 第20問　R(A) は A の元にはならない

第19問で追加した `R ∈ A` は、第10問と同じ同値を生みました。この追加の仮定について何が言えますか。

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`R ∈ A` と仮定します。第19問により `R ∈ R ↔ R ∉ R` です。順方向から自己所属を否定でき、逆方向から自己所属が得られるので矛盾します。したがって `R ∉ A` です。排中律を使わず、追加した仮定だけを退けました。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R A := by
  intro hRA
  have hi : E R R ↔ ¬ E R R := TextII.boundedRussellIff E A R hR hRA
  exact TextII.cantorNotIffNot (E R R) hi
```

</details>

## 第21問　R(A) ⊆ A と R(A) ∉ A は両立する

第17問と第20問を並べます。「`R` の元がすべて `A` に入る」と「`R` が `A` に入る」では、調べる対象がどう違いますか。

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A ∧ ¬ E R A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`x ∈ R` なら、限定条件の前半から `x ∈ A` です。したがって `R ⊆ A` です。一方、`R` 自身が `A` に属すると、第20問で見た矛盾が生じます。よって `R ∉ A` です。包含は `R` の元について、所属は `R` 自身について述べています。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A ∧ ¬ E R A := by
  constructor
  exact TextII.boundedRussellSubset E A R hR
  exact TextII.boundedRussellNotMem E A R hR
```

</details>

### 紙で考える課題

`A = {∅, {∅}}` とします。`A` の元を一つずつ調べて `R(A) = {x ∈ A | x ∉ x}` を求め、`R(A) ⊆ A` と `R(A) ∉ A` を確かめてください。

第22〜25問の二対象の模型では、出発点に何が入っていますか。ここでの `A` と同じものを表しているかも比べましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

**範囲に入っている二つの元を調べます。**

$A=\{\varnothing,\{\varnothing\}\}$ とします。$x$ が $A$ の元であることは分かっているので、残る条件は $x\notin x$ です。

| `x` | `x ∉ x` である理由 | `x ∈ R(A)` |
| --- | --- | --- |
| `∅` | 空集合には元がないので、`∅ ∉ ∅` です。 | 入ります |
| `{∅}` | 唯一の元は `∅` であり、`{∅}` 自身とは異なります。 | 入ります |

両方が残るので $R(A)=A$ です。したがって $R(A)\subseteq A$ です。一方、$A$ には相異なる二つの元があり、元が 0 個の $\varnothing$ とも、元が 1 個の $\{\varnothing\}$ とも異なります。よって $R(A)=A\notin A$ です。

**第22〜25問との違いは、何を出発点にしたかです。**

![所属の比較図。紙の課題の A には空集合とその一点集合の両方が入り、模型の true には false だけが入ります。](world22-membership.svg)

| 比べるもの | 紙の課題 | 二対象の模型 |
| --- | --- | --- |
| 調べる範囲 | `A = {∅, {∅}}` | `true` は `{∅}` を表します |
| その元 | `∅` と `{∅}` | `false` が表す `∅` だけです |
| 絞った結果 | `R(A) = A` | `true` のままです |

二つの記号を使う模型でも、`true` に属する対象は一つです。`false` と `true` の両方を元に持つ対象は、この模型にはありません。両方の例で自分自身に属する元が一つもないため、絞り込みでは元が減りません。補助教材の `Token` では、紙の課題の `A` も含む三つの対象を扱っています。

</details>

## 第22問　二対象の模型　唯一の所属

第21問の包含と非所属を、二つの対象だけで確かめられるでしょうか。

`false` を空集合 `∅`、`true` を一点集合 `{∅}` に見立てます。所属を `TextII.toyMem x y`、すなわち `x = false ∧ y = true` と決めます。ZFC の模型を作ることは目的に含めません。

```lean
example : TextII.toyMem false true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`false = false` と `true = true` はどちらも反射律で成り立ちます。これは `∅ ∈ {∅}` に当たります。二対象の間で成立する所属はこの一組だけです。

### Lean での証明

```lean
example : TextII.toyMem false true := by
  exact ⟨rfl, rfl⟩
```

</details>

## 第23問　二対象の模型　自己所属を調べる

第22問では左右に異なる値を置きました。同じ値を置いても、所属の二条件をともに満たせますか。

```lean
example (x : Bool) : ¬ TextII.toyMem x x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x = false` なら右側の条件、`x = true` なら左側の条件が破れます。`cases x` は `Bool` の二つの値を調べる操作です。任意の命題に排中律を適用する必要はありません。

### Lean での証明

```lean
example (x : Bool) : ¬ TextII.toyMem x x := by
  cases x <;> simp [TextII.toyMem]
```

</details>

## 第24問　二対象の模型　絞り込んでも変わらない例

第23問ではどちらの対象も自分に属しませんでした。`A` を `true` とすると、自己所属する元を除いた後も `true` を結果に選べるでしょうか。

```lean
example : TextII.BoundedRussellSpec TextII.toyMem true true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`true` の唯一の元 `false` は自分自身に属しません。絞り込みで取り除く元がないので、出発点と同じ `true` が限定条件を満たします。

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

## 第25問　二対象の模型　自分の部分集合でも自分の元ではない

第24問のように出発点と結果が一致する場合、第21問の二つの結論はどんな形になりますか。

```lean
example : TextII.ObjectSubset TextII.toyMem true true ∧ ¬ TextII.toyMem true true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`true` のどの元も当然 `true` に属します。しかし `true` 自身は `true` に属しません。集合で書けば `{∅} ⊆ {∅}` と `{∅} ∉ {∅}` です。

### Lean での証明

```lean
example : TextII.ObjectSubset TextII.toyMem true true ∧ ¬ TextII.toyMem true true := by
  exact TextII.boundedRussellBoth TextII.toyMem true true TextII.toyBounded
```

</details>

## 第26問　限定された集合形成から普遍集合を否定する

第15問のような普遍集合 `V` があるとします。`V` の中だけで Russell の条件を使えば、矛盾を避けられるでしょうか。

今回は `hSep` として、どの `A` についても限定条件を満たす `R` が存在すると仮定します。これは特定の条件に対する分出の仮定です。任意の関係 `E` が自動的に満たすわけではありません。

```lean
example {U : Type*} (E : U → U → Prop) (hSep : ∀ A : U, ∃ R : U, TextII.BoundedRussellSpec E A R) : ¬ ∃ V : U, ∀ x : U, E x V := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
普遍集合 `V` が存在すると仮定します。`hSep` を `V` に適用すれば、`V` の元のうち自分に属さないものを集めた対象 `R` があります。第20問から `R ∉ V` です。一方、`V` はすべての対象を含むので `R ∈ V` です。これは矛盾です。したがって、この分出を仮定すると普遍集合は存在しません。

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

### 紙で考える課題

第21回第32問で単射 `i : Set α → α` を仮定したときの復号写像を `f : α → Set α` とします。対角集合 `D = {x | x ∉ f x}` を出力する行を `d` としたら、`d` の所属はどうなりますか。

今回の `V` と `R` でも、同じ形の同値を書いてください。それぞれ、どの仮定が最後の一歩を可能にしていますか。

<details>
<summary>紙の課題の解答例を開く</summary>

**第21回第32問では、出力に対応する行を選びます。**

$i:\mathcal P(\alpha)\to\alpha$ が単射だと仮定します。復号写像 $f$ について、任意の $S\subseteq\alpha$ に対し $f(i(S))=S$ が成り立ちます。したがって $D=\{x\mid x\notin f(x)\}$ に対して $d=i(D)$ とすれば $f(d)=D$ です。

$$
d\in D\ \longleftrightarrow\ d\notin f(d)\ \longleftrightarrow\ d\notin D.
$$

一つ目の同値は対角集合の定義、二つ目は行の値が $D$ に等しいことによります。

**第22回第26問では、調べる範囲に普遍集合を選びます。**

仮定 `hSep` によって、$V$ の中で自分自身に属さないものを集めた $R$ が得られます。$x=R$ を代入すると

$$
R\in R\ \longleftrightarrow\ (R\in V\ \land\ R\notin R)
\ \longleftrightarrow\ R\notin R.
$$

最後の同値に効くのが普遍性です。$R\in V$ が分かるので、$R\notin R$ から連言を作り直せます。一般の $A$ ならこの一歩に必要な $R\in A$ は保証されず、第20問の結論 $R\notin A$ が得られます。

| 推論 | 第21回第32問 | 第22回第26問 |
| --- | --- | --- |
| 自分の位置を調べる条件 | `x ∉ f x` | `x ∈ V ∧ x ∉ x` |
| 最後の同値を成立させる事実 | `f d = D` | `R ∈ V` |
| その根拠 | 単射性を使って復号できること | `V` がすべての対象を含むこと |

どちらも `P ↔ ¬ P` の順方向で `¬ P` を得て、逆方向から `P` を取り戻すと矛盾します。**型にも注意しましょう。** 前者の `d` は `α` の元、`D` は `Set α` の元です。ここで問うのは `d ∈ D` です。後者では、同じ型の対象どうしの関係 `E` に `R` を二度入れられます。

[補助教材](../Test/World22Supplement.lean) の `noSurjViaSeparation` では、`E x y` を `x ∈ f y` と読んで、第26問から全射の不存在を導きます。全射を仮定すれば、任意の行を絞った集合にも、全体集合にも対応する行があるからです。この推論には排中律も選択公理も要りません。`noInjViaSeparation` では、単射からその全射を作る部分に第21回の復号写像を使い、`Classical.choice` への依存が現れます。

</details>

## 第27問　Russell の逆理を同値の二方向から示す

第11問の結論を、今度は第10〜12問の定理を使わずに導けますか。ここでは範囲を限らない `hR` に戻ります。

第21回第4問の `TextII.cantorNegOfIff` は、同値の順方向から否定を取り出す補題です。そこから先を自分で組み立てましょう。通常ルールでは、第10〜12問の定理、第21回第5問の `TextII.cantorNotIffNot` と、この問の結論を直接使うことはできません。

```lean
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`R` 自身を代入すると `R ∈ R ↔ R ∉ R` です。もし `R ∈ R` なら、順方向から `R ∉ R` も得られて矛盾します。これで `R ∉ R` が証明できました。逆方向にこの否定を渡すと `R ∈ R` が得られ、再び矛盾します。

最初の矛盾で否定を証明し、その否定を二度目の矛盾に使いました。排中律で二つの場合に分ける必要はありません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  have hi : E R R ↔ ¬ E R R := hR R
  have hn : ¬ E R R := TextII.cantorNegOfIff (E R R) hi
  have hp : E R R := hi.mpr hn
  exact hn hp
```

[補助教材](../Test/World22Supplement.lean) の `russellDirectNested` では、`TextII.cantorNegOfIff` が担当した否定の証明も `intro` から書けます。

### 第22回のまとめ

#### 集める範囲はどこか

`{x | x ∈ A ∧ P x}` では、すでにある `A` の元を条件 `P` で絞ります。`{x : ℤ | 0 ≤ x}` でも、型によって候補は整数に限られます。`Set.univ : Set α` は型 `α` の全体集合です。

#### Russell の逆理と無制限な内包

任意の条件に対して、その条件を満たすものをすべて元に持つ対象が存在すると仮定します。「自分自身に属さない」を選び、得られた対象 `R` 自身を代入すると、`R ∈ R ↔ R ∉ R` となって矛盾します。したがって、条件を書けるだけでそのような対象の存在を認めることはできません。

#### 範囲を限ると何が変わるか

`A` の中に限ると、`R ∈ R ↔ (R ∈ A ∧ R ∉ R)` です。矛盾を導くには `R ∈ A` という追加の仮定が要ります。こうして `R(A) ∉ A` が分かります。`R(A) ⊆ A` は各元についての主張なので、両立します。二対象の例では `R(A) = A` でも両立しました。

#### 普遍集合があったら

どの `A` に対してもこの絞り込みができるとします。すべての対象を含む普遍集合 `V` があれば、`R(V)` も `V` に属するはずです。これは第20問に反します。ここで使った存在の仮定は、第26問の `hSep` です。

#### 排中律を使ったか

第10〜12問、第18〜20問、第27問では、第21回第4・5問と同様に、自己所属を仮定して否定を得ます。逆方向を使えるときは、その否定から自己所属を取り戻せます。排中律で真偽を先に決める必要はありません。第23問の `cases` は、型 `Bool` の二つの値を調べています。

次の[第23回「ZFCの公理を眺める」](world23.md) では、どの公理がどんな集合の存在を保証するのかを確かめます。

</details>
