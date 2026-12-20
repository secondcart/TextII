# 第12回　順序関係

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全41問。最大元と極大元、上界と上限を区別することが目標です。各問の解答は必要なときだけ開いてください。第16・28・32・41問では紙の課題の解答例も別に開けます。

[通常の Lean で試す補助教材](../Test/World12Supplement.lean) では、真部分集合の極大性や区間の端点、整除順序の例を確かめられます。

## 第1問　包含関係は半順序

第10回で調べた反射性・反対称性・推移性の三つを満たす関係を半順序といいます。例えば、二つの集合が互いに相手を含むとき、なぜ同じ集合だと分かるでしょうか。

```lean
example {α : Type*} : TextII.IsPartialRel (fun S T : Set α => S ⊆ T) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各集合は自分自身を含み、互いに含み合う二集合は等しく、包含は推移します。この三つを合わせると集合の包含は半順序です。

### Lean での証明

```lean
example {α : Type*} : TextII.IsPartialRel (fun S T : Set α => S ⊆ T) := by
  unfold TextII.IsPartialRel
  constructor
  intro S x hx
  exact hx
  constructor
  intro S T hST hTS
  exact Set.Subset.antisymm hST hTS
  intro S T V hST hTV x hx
  have hxT : x ∈ T := hST hx
  exact hTV hxT
```

</details>

## 第2問　正の自然数の整除：反射性

ここでの台集合は第4回で定義した正の自然数 `TextII.PosNat` です。`TextII.dvdOrder a b` は「a が b を割り切る」という関係です。まず、自分自身を割り切れることを確かめましょう。画面の `↑a` は `a.val` を表します。

```lean
example : TextII.RelRefl TextII.dvdOrder := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の自然数 a はそれ自身の 1 倍です。台集合を正の自然数に制限しても、同じ商 1 が反射性の証人になります。

### Lean での証明

```lean
example : TextII.RelRefl TextII.dvdOrder := by
  intro a
  refine ⟨1, ?_⟩
  ring
```

</details>

## 第3問　正の自然数の整除：反対称性

第10回第21問では、符号が違う整数が互いに割り切れることがありました。正の自然数に限ると、割る数と割られる数の大小について何が言えますか。`b.property` は `0 < b.val` の証明です。

```lean
example : TextII.RelAntisymm TextII.dvdOrder := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の自然数が互いに割り切れるなら、それぞれ相手以下です。両方向の不等式から値が等しくなり、正の自然数としても一致します。

### Lean での証明

```lean
example : TextII.RelAntisymm TextII.dvdOrder := by
  intro a b hab hba
  have h1 : a.val ≤ b.val := Nat.le_of_dvd b.property hab
  have h2 : b.val ≤ a.val := Nat.le_of_dvd a.property hba
  apply Subtype.ext
  exact le_antisymm h1 h2
```

</details>

## 第4問　正の自然数の整除：推移性

第10回第19問の整除の推移性を、正の自然数でも示しましょう。二つの仮定からそれぞれ商を取り出すと、どの文字を消去できるでしょうか。

```lean
example : TextII.RelTrans TextII.dvdOrder := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
a が b を、b が c を割るとき、二つの整数倍の式をつなげば c は a の倍数です。商を掛けたものが新しい商になります。

### Lean での証明

```lean
example : TextII.RelTrans TextII.dvdOrder := by
  intro a b c hab hbc
  rcases hab with ⟨k, hk⟩
  rcases hbc with ⟨l, hl⟩
  refine ⟨k * l, ?_⟩
  rw [hl, hk]
  ring
```

</details>

## 第5問　正の自然数の整除は半順序

第2〜4問の結果を `TextII.IsPartialRel` の定義に沿って並べます。最初の `constructor` で、三条件はどのように分かれますか。

```lean
example : TextII.IsPartialRel TextII.dvdOrder := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
整除の反射性と推移性に、正の自然数に制限して得た反対称性を加えると半順序になります。整数で生じた符号の反例はここでは起こりません。

### Lean での証明

```lean
example : TextII.IsPartialRel TextII.dvdOrder := by
  constructor
  exact TextII.dvdOrderRefl
  constructor
  exact TextII.dvdOrderAnti
  exact TextII.dvdOrderTrans
```

</details>

## 第6問　実数の比較可能性

4 と 6 はどちらも相手を割り切れません。実数の通常の大小関係では、比較できない組があるでしょうか。`TextII.IsTotalRel` が表すのは比較可能性です。半順序にこの性質を加えると全順序になります。

```lean
example : TextII.IsTotalRel (fun a b : ℝ => a ≤ b) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
実数 a と b では、a ≤ b と b ≤ a の少なくとも一方が成り立ちます。等しいときは両方が成り立つので、二者択一を要求していません。

### Lean での証明

```lean
example : TextII.IsTotalRel (fun a b : ℝ => a ≤ b) := by
  intro a b
  exact le_total a b
```

</details>

## 第7問　最大元の一意性

`R a b` を「a は b 以下」と読みます。B の最大元 m には、`m ∈ B` と「B のすべての元が m 以下」という二つの条件があります。最大元の候補が二つあるとき、どこで所属の条件が効くでしょうか。

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) (hn : TextII.GreatestIn R B n) : m = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二つの最大元 m, n を取ります。m は集合の元なので最大元 n 以下です。逆に n も最大元 m 以下です。反対称性から m = n となるため、最大元が存在すれば一意です。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) (hn : TextII.GreatestIn R B n) : m = n := by
  have hmn : R m n := hn.2 m hm.1
  have hnm : R n m := hm.2 n hn.1
  exact hR.2.1 m n hmn hnm
```

</details>

## 第8問　最小元の一意性

最小元は B に属し、B のすべての元以下です。第7問の証明を振り返り、`R m n` を得るために m と n のどちらの最小性を使うか考えましょう。

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) (hn : TextII.LeastIn R B n) : m = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
最小元 m はすべての元以下なので n 以下です。最小元 n についても同様に n は m 以下です。半順序の反対称性を使うと m と n は一致します。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m n : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) (hn : TextII.LeastIn R B n) : m = n := by
  have hmn : R m n := hm.2 n hn.1
  have hnm : R n m := hn.2 m hm.1
  exact hR.2.1 m n hmn hnm
```

</details>

## 第9問　最大元なら極大元

極大元とは、B の中で自分より真に大きい元がない元です。自分と比較できない元があっても構いません。最大元の上に別の元があると仮定すると、反対称性から何が分かりますか。

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) : TextII.MaximalIn R B m := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
最大元より上にある集合の元を取ると、最大性から逆向きの不等式も成り立ちます。反対称性によりその元は最大元自身です。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.GreatestIn R B m) : TextII.MaximalIn R B m := by
  refine ⟨hm.1, ?_⟩
  intro h
  rcases h with ⟨b, hb, hmb, hne⟩
  have hbm : R b m := hm.2 b hb
  exact hne (hR.2.1 m b hmb hbm)
```

</details>

## 第10問　最小元なら極小元

第9問の順序の向きを逆にします。`TextII.MinimalIn` では、m より真に小さい元 b の条件を `R b m ∧ b ≠ m` と書きます。どちら向きの比較が最小性から得られますか。

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) : TextII.MinimalIn R B m := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
最小元の下に別の元があると仮定しても、最小性から両向きの比較が成立して二元は一致します。したがって最小元は極小です。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) : TextII.MinimalIn R B m := by
  refine ⟨hm.1, ?_⟩
  intro h
  rcases h with ⟨b, hb, hbm, hne⟩
  have hmb : R m b := hm.2 b hb
  exact hne (hR.2.1 b m hbm hmb)
```

</details>

## 第11問　全順序では極大元が最大元になる

第9問の逆を考えます。全順序なら、B の任意の元 b と極大元 m を比較できます。`R m b` の場合も `R b m` を示すにはどうすればよいでしょうか。

比較の向きは仮定 `ht` から取り出します。その後、`m = b` かどうかを `by_cases` で分けるところで排中律を使います。

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (ht : TextII.IsTotalRel R) (hm : TextII.MaximalIn R B m) : TextII.GreatestIn R B m := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
比較可能性から、任意の b について `R b m` または `R m b` が得られます。後者で m と b が等しくなければ極大性に反します。等しければ反射性から `R b m` が従います。排中律を使ったのは、`by_cases` で等号が成り立つかどうかを分けたところです。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (ht : TextII.IsTotalRel R) (hm : TextII.MaximalIn R B m) : TextII.GreatestIn R B m := by
  refine ⟨hm.1, ?_⟩
  intro b hb
  rcases ht b m with hbm | hmb
  exact hbm
  by_cases heq : m = b
  rw [← heq]
  exact hR.1 m
  exfalso
  exact hm.2 ⟨b, hb, hmb, heq⟩
```

</details>

## 第12問　一点を除いた集合は真部分集合

`TextII.properSets X` は X の真部分集合全体です。`S ⊆ X` に加えて `S ≠ X` が必要です。X から元 a を一つ除いたとき、二つの集合を区別できる元は何でしょうか。

```lean
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : X \ {a} ∈ TextII.properSets X := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
X から a を取り除いた集合は X に含まれます。a 自身が X にだけ属するので、等号は成立しません。

### Lean での証明

```lean
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : X \ {a} ∈ TextII.properSets X := by
  constructor
  intro x hx
  exact hx.1
  intro heq
  rw [← heq] at ha
  exact ha.2 (Set.mem_singleton_iff.mpr rfl)
```

</details>

## 第13問　一点を除いた真部分集合は極大

第12問の `X \ {a}` を含む真部分集合 T を考えます。T が a まで含んでいたら、X のどの元が T から漏れるでしょうか。

`X ⊆ T` を示す際に、任意の元 y が a と等しいかどうかを `by_cases` で分けます。ここで排中律を使います。

```lean
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : TextII.MaximalIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) (X \ {a}) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`X \ {a}` を含む真部分集合 T を取ります。もし a も T に入れば、X の任意の元 y は、a なら仮定から、a と異なれば包含から T に入ります。すると `T = X` となり矛盾します。したがって T は a を含まず、`X \ {a}` と一致します。`y = a` かどうかを分けるところで排中律を使いました。

### Lean での証明

```lean
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : TextII.MaximalIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) (X \ {a}) := by
  refine ⟨TextII.omitProper X a ha, ?_⟩
  intro h
  rcases h with ⟨T, hT, hsub, hne⟩
  apply hne
  apply Set.Subset.antisymm hsub
  intro x hx
  refine ⟨hT.1 hx, ?_⟩
  intro hxa
  have heq : x = a := Set.mem_singleton_iff.mp hxa
  subst x
  apply hT.2
  apply Set.Subset.antisymm hT.1
  intro y hy
  by_cases hyEq : y = a
  rw [hyEq]
  exact hx
  apply hsub
  refine ⟨hy, ?_⟩
  intro h
  exact hyEq (Set.mem_singleton_iff.mp h)
```

</details>

## 第14問　3 を除いた集合は極大元

`TextII.X3 = {1, 2, 3}` とします。第13問を使って、3 を除いた集合が真部分集合の中で極大であることを確かめましょう。

```lean
example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {3}) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`{1, 2}` を真に大きくするには 3 を加えるしかなく、そうすると `{1, 2, 3}` 全体になります。したがって `{1, 2}` は真部分集合の中で極大です。

### Lean での証明

```lean
example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {3}) := by
  apply TextII.omitMaximal
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]
```

</details>

## 第15問　二つの真部分集合を比べる

第14問の極大元は、ほかの真部分集合をすべて含むのでしょうか。今度は 2 を除いた集合を左辺に置きます。包含を否定するには、どちらにだけ属する元を探せばよいでしょうか。

```lean
example : ¬ (TextII.X3 \ {2} ⊆ TextII.X3 \ {3}) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
例えば 3 は `{1, 3}` の元ですが、`{1, 2}` の元ではありません。よって前者は後者に含まれません。包含を否定するには、左に属して右に属さない元が一つあれば十分です。

### Lean での証明

```lean
example : ¬ (TextII.X3 \ {2} ⊆ TextII.X3 \ {3}) := by
  intro h
  have hx : (3 : ℕ) ∈ TextII.X3 \ {2} := by norm_num [TextII.X3]
  have hy := h hx
  exact hy.2 (Set.mem_singleton_iff.mpr rfl)
```

</details>

## 第16問　極大元が最大元でない例

第14問では 3 を除いた集合が極大だと分かりました。もしこれが最大元でもあれば、第15問で比べた二つの集合の間にどんな包含が成り立つでしょうか。

```lean
example : ¬ TextII.GreatestIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {3}) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
仮に `{1, 2}` が最大元なら、真部分集合 `{1, 3}` もそこに含まれるはずです。第15問よりこの包含は成り立ちません。第14問と合わせると、`{1, 2}` は極大元でありながら最大元ではないと分かります。

### Lean での証明

```lean
example : ¬ TextII.GreatestIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {3}) := by
  intro hm
  apply TextII.omitTwoNotSubset
  apply hm.2
  apply TextII.omitProper
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]
```

</details>

### 紙で考える課題


`{1, 2, 3}` の真部分集合をすべて書き、包含関係のハッセ図を描いてください。小さい集合を下に置き、間に別の集合が入らない二つだけを線で結びます。極大元をすべて挙げ、最大元があるかどうかを説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

真部分集合は、空集合 1 個、一点集合 3 個、二元集合 3 個で、合計 **7 個** です。全体集合 `{1, 2, 3}` は入れません。

![空集合から三つの一点集合を経て、三つの極大元へ上がるハッセ図](world12-hasse.svg)

線を下から上にたどると、元が一つ増えます。例えば `{1}` のすぐ上にあるのは `{1, 2}` と `{1, 3}` です。空集合と二元集合の間には一点集合が入るので、そこに直接の線は引きません。

**極大元**は `{1, 2}`、`{1, 3}`、`{2, 3}` の三つです。どれも欠けている元を一つ加えると全体集合になってしまいます。空集合と一点集合には、まだ上に進む線があります。

**最大元はありません。** 例えば `{1, 2}` と `{1, 3}` の両方を含むには 1、2、3 をすべて含む必要があります。図の中で `{1, 3}` を高く描いたのは線が交わらないようにするためです。包含を読み取るときは、上向きに線をたどれるかを見ます。

</details>

## 第17問　二つの集合をともに含む真部分集合はない

第15問の二つの集合を両方とも含む真部分集合があるか、一般の X で考えます。`a ≠ b` のもとで、X の任意の元 x がどちらか一方に入ることを示しましょう。

`x = a` かどうかを `by_cases` で分けるときに排中律を使います。等しい場合は `subst x` で、仮定の中の x も a に置き換えられます。

```lean
example {α : Type*} (X : Set α) (a b : α) (hne : a ≠ b) : ¬ ∃ T ∈ TextII.properSets X, X \ {a} ⊆ T ∧ X \ {b} ⊆ T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x ∈ X` とします。`x = a` なら `a ≠ b` より `x ∈ X \ {b}` です。`x ≠ a` なら `x ∈ X \ {a}` です。この二つの場合を分けるのに排中律を使いました。両方の集合を含む T は X のすべての元を含むので、X の真部分集合にはなれません。

### Lean での証明

```lean
example {α : Type*} (X : Set α) (a b : α) (hne : a ≠ b) : ¬ ∃ T ∈ TextII.properSets X, X \ {a} ⊆ T ∧ X \ {b} ⊆ T := by
  intro h
  rcases h with ⟨T, hT, haT, hbT⟩
  apply hT.2
  apply Set.Subset.antisymm hT.1
  intro x hx
  by_cases hxa : x = a
  apply hbT
  subst x
  refine ⟨hx, ?_⟩
  intro h
  exact hne (Set.mem_singleton_iff.mp h)
  apply haT
  refine ⟨hx, ?_⟩
  intro h
  exact hxa (Set.mem_singleton_iff.mp h)
```

</details>

## 第18問　真部分集合全体に最大元はない

第16問では一つの候補を退けました。今度はどんな真部分集合も最大元になれないことを示します。X に異なる二元があるとき、第12問と第17問をどう組み合わせればよいでしょうか。

```lean
example {α : Type*} (X : Set α) (a b : α) (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) : ¬ ∃ m, TextII.GreatestIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) m := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
異なる二元 a,b を取ります。最大の真部分集合があれば、a を除いた集合と b を除いた集合の両方を含みます。その和集合は全体なので、最大の候補が真部分集合であることに矛盾します。

### Lean での証明

```lean
example {α : Type*} (X : Set α) (a b : α) (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) : ¬ ∃ m, TextII.GreatestIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) m := by
  intro h
  rcases h with ⟨m, hm⟩
  apply TextII.noUpperOmissions X a b hne
  refine ⟨m, hm.1, ?_, ?_⟩
  exact hm.2 _ (TextII.omitProper X a ha)
  exact hm.2 _ (TextII.omitProper X b hb)
```

</details>

## 第19問　上限の一意性

B のすべての元以上にある元を B の上界といいます。上界自身は B に属さなくても構いません。上界のうち最小のものが上限です。第7問と同じく、二つの候補を両方向に比較しましょう。

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.SupIn R B s) (ht : TextII.SupIn R B t) : s = t := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二つの上限 s,t があるとします。t は上界なので、最小の上界 s は t 以下です。逆も同じ理由で t は s 以下です。反対称性から s = t が従います。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.SupIn R B s) (ht : TextII.SupIn R B t) : s = t := by
  have hst : R s t := hs.2 t ht.1
  have hts : R t s := ht.2 s hs.1
  exact hR.2.1 s t hst hts
```

</details>

## 第20問　下限の一意性

下界とは B のすべての元以下の元で、下限は下界のうち最大のものです。第19問と比較の向きが逆になります。どちらの下限の最大性を使えば `R s t` が得られますか。

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.InfIn R B s) (ht : TextII.InfIn R B t) : s = t := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
s,t はともに下界です。s が最大の下界であることから t ≤ s、t が最大の下界であることから s ≤ t を得ます。反対称性によって二つは一致します。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {s t : α} (hR : TextII.IsPartialRel R) (hs : TextII.InfIn R B s) (ht : TextII.InfIn R B t) : s = t := by
  have hst : R s t := ht.2 s hs.1
  have hts : R t s := hs.2 t ht.1
  exact hR.2.1 s t hst hts
```

</details>

## 第21問　最大元なら上限

B の最大元 m は、B のすべての元以上なので上界です。任意の上界 u と m を比べるとき、`m ∈ B` をどう使えるでしょうか。ここでは半順序の三条件を仮定しません。

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.GreatestIn R B m) : TextII.SupIn R B m := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
最大元は上界であり、自身も集合の元です。したがってどの上界も最大元以上なので、最大元は上界の中で最小です。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.GreatestIn R B m) : TextII.SupIn R B m := by
  constructor
  exact hm.2
  intro u hu
  exact hu m hm.1
```

</details>

## 第22問　集合に属する上限なら最大元

第21問の逆を考えます。上限 s が上界であることは分かっています。最大元の二つの条件のうち、まだ足りないのはどちらでしょうか。

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.SupIn R B s) (hmem : s ∈ B) : TextII.GreatestIn R B s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
上限はもともと全要素以上です。上限自身が集合に属すれば、最大元に必要な二条件がそろいます。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.SupIn R B s) (hmem : s ∈ B) : TextII.GreatestIn R B s := by
  exact ⟨hmem, hs.1⟩
```

</details>

## 第23問　最小元なら下限

最小元 m と任意の下界 l を比べます。第21問で上界の条件を最大元に適用したように、今度は下界の条件をどの元に使いますか。

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.LeastIn R B m) : TextII.InfIn R B m := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
最小元は下界です。しかも集合の一員なので、ほかのどの下界もこの元以下となり、下界の中で最大です。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hm : TextII.LeastIn R B m) : TextII.InfIn R B m := by
  constructor
  exact hm.2
  intro l hl
  exact hl m hm.1
```

</details>

## 第24問　集合に属する下限なら最小元

第22問を下限について言い換えます。下限の定義のうち、最小元の証明にはどの部分があれば十分でしょうか。

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.InfIn R B s) (hmem : s ∈ B) : TextII.LeastIn R B s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
下限はすべての元以下です。その値が集合内で実現されていれば、集合の中で最も小さい元になります。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {s : α} (hs : TextII.InfIn R B s) (hmem : s ∈ B) : TextII.LeastIn R B s := by
  exact ⟨hmem, hs.1⟩
```

</details>

## 第25問　二つの一点集合の上界

包含順序で、二つの一点集合を元とする `TextII.singletons12 = {{1}, {2}}` を考えます。上界の候補 U は `Set ℕ` 全体から選びます。U に 1 と 2 のほかの自然数が入っていてもよいでしょうか。

二元集合への所属は二つの等号の選言に直せます。`Or.inl rfl` は `left` の後に `rfl` とするのと同じで、最初の元の所属を示します。二番目には `Or.inr rfl` を使います。

```lean
example (U : Set ℕ) : TextII.Upper (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 U ↔ (1 ∈ U ∧ 2 ∈ U) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
U が上界なら `{1} ⊆ U` かつ `{2} ⊆ U` なので、1 と 2 がともに U に属します。逆にこの二数を含めば両方の一点集合を含みます。ほかの自然数がいくつ入っていてもよく、例えば自然数全体も上界です。

### Lean での証明

```lean
example (U : Set ℕ) : TextII.Upper (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 U ↔ (1 ∈ U ∧ 2 ∈ U) := by
  constructor
  intro h
  have h1 : ({1} : Set ℕ) ⊆ U := h {1} (Or.inl rfl)
  have h2 : ({2} : Set ℕ) ⊆ U := h {2} (Or.inr rfl)
  constructor
  exact h1 (Set.mem_singleton_iff.mpr rfl)
  exact h2 (Set.mem_singleton_iff.mpr rfl)
  intro h S hS x hx
  rcases hS with heq | heq
  subst S
  have he : x = 1 := Set.mem_singleton_iff.mp hx
  subst x
  exact h.1
  subst S
  have he : x = 2 := Set.mem_singleton_iff.mp hx
  subst x
  exact h.2
```

</details>

## 第26問　二つの一点集合の上限

第25問で分かった上界の条件を使います。上界のどれにも必ず含まれる数だけを集めたとき、その集合自身も上界になるでしょうか。

```lean
example : TextII.SupIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 ({1, 2} : Set ℕ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
{1, 2} は二つの一点集合を含み、それらを含むどの集合にも含まれます。この二つの包含の向きが上限を決めます。

### Lean での証明

```lean
example : TextII.SupIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 ({1, 2} : Set ℕ) := by
  constructor
  apply (TextII.singletonUpperIff _).mpr
  constructor
  simp
  simp
  intro U hU x hx
  have h := (TextII.singletonUpperIff U).mp hU
  rcases hx with heq | heq
  subst x
  exact h.1
  subst x
  exact h.2
```

</details>

## 第27問　二つの一点集合の下界

第25問と同じ `Set ℕ` 全体から、今度は下界 L を探します。`Or.inl rfl` と `Or.inr rfl` で二つの一点集合の所属を示し、どちらにも含まれる L に元があり得るかを考えましょう。

```lean
example (L : Set ℕ) : TextII.Lower (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 L ↔ L = ∅ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
下界 L に元があれば、それは同時に 1 と 2 に等しくなります。よって L は空で、実際に空集合は両方の部分集合です。

### Lean での証明

```lean
example (L : Set ℕ) : TextII.Lower (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 L ↔ L = ∅ := by
  constructor
  intro h
  have h1 : L ⊆ ({1} : Set ℕ) := h {1} (Or.inl rfl)
  have h2 : L ⊆ ({2} : Set ℕ) := h {2} (Or.inr rfl)
  apply Set.Subset.antisymm
  intro x hx
  have he1 : x = 1 := Set.mem_singleton_iff.mp (h1 hx)
  have he2 : x = 2 := Set.mem_singleton_iff.mp (h2 hx)
  exfalso
  omega
  exact Set.empty_subset L
  intro h
  subst L
  intro S hS
  exact Set.empty_subset S
```

</details>

## 第28問　二つの一点集合の下限

第27問では下界の候補が一つに絞れました。それが下界であることと、どの下界もそれに含まれることを分けて確かめましょう。

```lean
example : TextII.InfIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 (∅ : Set ℕ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの一点集合に共通する元はありません。下界が空集合ただ一つなら、それが下界の中で最大、すなわち下限です。

### Lean での証明

```lean
example : TextII.InfIn (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 (∅ : Set ℕ) := by
  constructor
  exact (TextII.singletonLowerIff ∅).mpr rfl
  intro L hL
  have he : L = ∅ := (TextII.singletonLowerIff L).mp hL
  subst L
  exact Set.empty_subset ∅
```

</details>

### 紙で考える課題


`Set ℕ` 全体を包含で順序付け、`TextII.singletons12 = {{1}, {2}}` の上界・上限・下界・下限を表にまとめてください。上界と下界は、候補をすべて表す条件で書きましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

対象は二つの集合 `{1}` と `{2}` です。台集合は `Set ℕ` 全体なので、上界の候補には 1、2 以外の自然数も入れられます。

| 調べるもの | 答え | 理由 |
| --- | --- | --- |
| 上界 | `{1, 2} ⊆ U` を満たすすべての U | 二つの一点集合をどちらも含む条件です。 |
| 上限 | `{1, 2}` | 自身が上界で、どの上界にも含まれます。 |
| 下界 | `∅` だけ | 両方の一点集合に共通する元はありません。 |
| 下限 | `∅` | 唯一の下界なので、下界の中で最大です。 |

例えば `{1, 2, 4}` も上界ですが、そこから 4 を除いても上界のままです。上限も下限も `TextII.singletons12` 自身には属しません。

</details>

## 第29問　開区間で上界候補を超える点を探す

実数の開区間 `Set.Ioo 0 1` は `0 < x ∧ x < 1` を満たす点からなります。1 未満の実数 u をどこに置いても、区間内で u より大きい点を見つけられるでしょうか。u が負の場合にも使える選び方を考えましょう。

```lean
example (u : ℝ) (hu : u < 1) : ∃ x ∈ Set.Ioo (0 : ℝ) 1, u < x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`v = max u 0` とおきます。`v < 1` なので、中点 `(v + 1) / 2` は v より大きく 1 より小さくなります。`0 ≤ v` かつ `u ≤ v` なので、選んだ点は開区間に属し u を超えます。

### Lean での証明

```lean
example (u : ℝ) (hu : u < 1) : ∃ x ∈ Set.Ioo (0 : ℝ) 1, u < x := by
  have h0 : (0 : ℝ) ≤ max u 0 := le_max_right u 0
  have h1 : u ≤ max u 0 := le_max_left u 0
  have hz : (0 : ℝ) < 1 := zero_lt_one
  have ht : max u 0 < 1 := max_lt_iff.mpr ⟨hu, hz⟩
  refine ⟨(max u 0 + 1) / 2, ?_, ?_⟩
  constructor
  linarith
  linarith
  linarith
```

</details>

## 第30問　開区間 (0,1) の上限は1

1 は開区間 `(0, 1)` の外にあります。上限であることを示すのに、1 自身が区間に属する必要はあるでしょうか。

任意の上界 u について `1 ≤ u` を示すとき、`by_contra` でその否定を仮定します。この背理法で排中律を使い、第29問の点と上界の条件を突き合わせます。

```lean
example : TextII.SupIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
区間の各点は 1 未満なので、1 は上界です。上界 u が 1 未満なら、第29問より u を超える区間内の点が存在し、上界の条件に反します。したがって `1 ≤ u` です。この不等式を示す背理法で排中律を使いました。

### Lean での証明

```lean
example : TextII.SupIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 1 := by
  constructor
  intro x hx
  exact le_of_lt hx.2
  intro u hu
  by_contra h
  have hu1 : u < 1 := lt_of_not_ge h
  rcases TextII.intervalWitness u hu1 with ⟨x, hx, hux⟩
  have hle : x ≤ u := hu x hx
  linarith
```

</details>

## 第31問　開区間の反転

数直線上で x を `1 - x` に移すと、0 と 1 の位置が入れ替わります。区間の内側の点はどこへ移るでしょうか。次の問題で、上端についての結果を下端に応用します。

```lean
example (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
0 < x < 1 なら 0 < 1 − x < 1 です。中点を軸に区間を折り返すこの操作は、上端と下端の役割を入れ替えます。

### Lean での証明

```lean
example (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  constructor
  linarith
  linarith
```

</details>

## 第32問　開区間 (0,1) の下限は0

もし下界 l が正なら、`1 - l` は 1 より小さくなります。第29問で得られる点を第31問の方法で移すと、l との大小はどうなるでしょうか。

任意の下界について `l ≤ 0` を示すとき、第30問と同じく `by_contra` による背理法で排中律を使います。

```lean
example : TextII.InfIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
0 は下界です。正の下界 l があれば、第29問より `1 - l < x` を満たす区間内の点 x があります。第31問より `1 - x` も区間内にあり、`1 - x < l` は下界の条件に反します。したがってすべての下界は 0 以下です。この背理法で排中律を使いました。

### Lean での証明

```lean
example : TextII.InfIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 0 := by
  constructor
  intro x hx
  exact le_of_lt hx.1
  intro l hl
  by_contra h
  have hp : 0 < l := lt_of_not_ge h
  have hu : 1 - l < (1 : ℝ) := sub_lt_self 1 hp
  rcases TextII.intervalWitness (1 - l) hu with ⟨x, hx, hux⟩
  have hy : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := TextII.reflectInterval x hx
  have hle : l ≤ 1 - x := hl _ hy
  linarith
```

</details>

### 紙で考える課題


実数の通常の順序で、閉区間 `[0, 1]` と開区間 `(0, 1)` の最大元と上限を比べてください。それぞれ、上限が区間に属するかどうかはどんな違いを生みますか。

<details>
<summary>紙の課題の解答例を開く</summary>

| 区間 | 最大元 | 上限 | 上限は区間に属するか |
| --- | --- | --- | --- |
| `[0, 1]` | 1 | 1 | はい |
| `(0, 1)` | なし | 1 | いいえ |

閉区間では 1 が区間の元で、ほかのどの元以上でもあるため最大元です。第21問より上限でもあります。

開区間でも 1 は上界です。1 より小さい候補 u は、第29問より u を超える区間内の点があるので上界になれません。したがって上限は 1 です。もし最大元があれば第21問と上限の一意性から 1 に等しくなりますが、1 はこの区間に属しません。直接には、どの `x ∈ (0, 1)` に対しても `(x + 1) / 2` が区間内のさらに大きい点です。

</details>

## 第33問　冪集合の最大元

第1問で扱った包含関係を、任意の集合 X の冪集合に制限します。第18問で調べた真部分集合全体と比べて、今度はどんな集合を候補に加えられますか。

```lean
example {α : Type*} (X : Set α) : TextII.GreatestIn (fun S T : Set α => S ⊆ T) (Set.powerset X) X := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
X 自身は X の部分集合なので冪集合に入ります。さらに冪集合のどの元も X に含まれます。所属と上界の条件が両方そろい、最大元は X です。

### Lean での証明

```lean
example {α : Type*} (X : Set α) : TextII.GreatestIn (fun S T : Set α => S ⊆ T) (Set.powerset X) X := by
  constructor
  intro x hx
  exact hx
  intro S hS
  exact hS
```

</details>

## 第34問　冪集合の最小元

X のすべての部分集合に含まれる集合を探します。X 自身が空集合の場合にも同じ証明が通るか、確かめましょう。

```lean
example {α : Type*} (X : Set α) : TextII.LeastIn (fun S T : Set α => S ⊆ T) (Set.powerset X) ∅ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
空集合は X の部分集合なので冪集合の元です。また、どの部分集合にも空集合は含まれます。よって包含順序で空集合は冪集合の最小元になります。

### Lean での証明

```lean
example {α : Type*} (X : Set α) : TextII.LeastIn (fun S T : Set α => S ⊆ T) (Set.powerset X) ∅ := by
  constructor
  exact Set.empty_subset X
  intro S hS
  exact Set.empty_subset S
```

</details>

## 第35問　一点集合を冪集合の元にする

次の問題で、冪集合の中の二つの元を比較します。準備として、`a ∈ X` から `{a} ∈ 𝒫 X` を導きましょう。所属記号の左に置くものが元 a から一点集合に変わることに注目してください。

```lean
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : ({a} : Set α) ∈ Set.powerset X := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`{a} ∈ 𝒫 X` は `{a} ⊆ X` と同じ条件です。`{a}` の任意の元は a に等しく、仮定より a は X の元です。したがってこの包含が成り立ちます。

### Lean での証明

```lean
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : ({a} : Set α) ∈ Set.powerset X := by
  intro x hx
  have heq : x = a := Set.mem_singleton_iff.mp hx
  subst x
  exact ha
```

</details>

## 第36問　二元集合の冪集合は全順序でない

最大元と最小元が両方あると、どの二元も比較できるでしょうか。`TextII.X2 = {1, 2}` の冪集合で調べます。

第25問の `Or.inl rfl` と `Or.inr rfl` が、ここでは数 1 と 2 の所属を示します。第35問でそれぞれの一点集合を冪集合の元にできます。

```lean
example : ¬ (∀ S ∈ Set.powerset TextII.X2, ∀ T ∈ Set.powerset TextII.X2, S ⊆ T ∨ T ⊆ S) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
{1} と {2} はともに {1,2} の部分集合です。しかし 1 は {2} に入らず、2 は {1} に入りません。比較不能な二元があるので、この冪集合は全順序になりません。

### Lean での証明

```lean
example : ¬ (∀ S ∈ Set.powerset TextII.X2, ∀ T ∈ Set.powerset TextII.X2, S ⊆ T ∨ T ⊆ S) := by
  intro h
  have h1 : (1 : ℕ) ∈ TextII.X2 := Or.inl rfl
  have h2 : (2 : ℕ) ∈ TextII.X2 := Or.inr rfl
  have hs : ({1} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 1 h1
  have ht : ({2} : Set ℕ) ∈ Set.powerset TextII.X2 := TextII.singletonSubset TextII.X2 2 h2
  rcases h _ hs _ ht with hst | hts
  have he : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp (hst (Set.mem_singleton_iff.mpr rfl))
  omega
  have he : (2 : ℕ) = 1 := Set.mem_singleton_iff.mp (hts (Set.mem_singleton_iff.mpr rfl))
  omega
```

</details>

## 第37問　最小公倍数12の整除条件

第5問の整除順序に戻る前に、自然数で公倍数の条件を調べます。`Nat.lcm 4 6` は 4 と 6 の最小公倍数です。「最小公倍数が u を割り切る」を、二つの整除に言い換えましょう。

```lean
example (u : ℕ) : 12 ∣ u ↔ (4 ∣ u ∧ 6 ∣ u) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
4 と 6 の最小公倍数は 12 です。したがって両方の倍数であることと 12 の倍数であることが同値になります。

### Lean での証明

```lean
example (u : ℕ) : 12 ∣ u ↔ (4 ∣ u ∧ 6 ∣ u) := by
  have h : Nat.lcm 4 6 = 12 := rfl
  rw [← h]
  exact Nat.lcm_dvd_iff
```

</details>

## 第38問　整除順序の上界と 12 の倍数

正の自然数の整除順序で `TextII.B46 = {TextII.p4, TextII.p6}` の上界を調べます。画面の `12 ∣ ↑u` は `12 ∣ u.val` と書けます。

`Or.inl rfl` は 4、`Or.inr rfl` は 6 がこの集合に属することを示します。第25問の包含の代わりに、今回はどの整除が得られますか。

```lean
example (u : TextII.PosNat) : TextII.Upper TextII.dvdOrder TextII.B46 u ↔ 12 ∣ u.val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
上界である条件は、4 と 6 の両方で割り切れることです。最小公倍数が 12 なのでこれは 12 の倍数であることと同値です。逆に 12 の倍数なら確かに 4 と 6 の公倍数です。

### Lean での証明

```lean
example (u : TextII.PosNat) : TextII.Upper TextII.dvdOrder TextII.B46 u ↔ 12 ∣ u.val := by
  constructor
  intro h
  have h4 : TextII.dvdOrder TextII.p4 u := h TextII.p4 (Or.inl rfl)
  have h6 : TextII.dvdOrder TextII.p6 u := h TextII.p6 (Or.inr rfl)
  apply (TextII.dvd12Iff u.val).mpr
  exact ⟨h4, h6⟩
  intro h b hb
  have hd := (TextII.dvd12Iff u.val).mp h
  rcases hb with heq | heq
  subst b
  exact hd.1
  subst b
  exact hd.2
```

</details>

## 第39問　整除順序での上限は 12

第38問の同値を両方向に使います。12 自身が上界であることと、12 が任意の上界以下であることには、それぞれどちらの向きが必要でしょうか。

```lean
example : TextII.SupIn TextII.dvdOrder TextII.B46 TextII.p12 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
12 は 4 と 6 の両方で割り切れます。どの上界も 12 の倍数なので、整除順序において 12 はどの上界以下でもあります。よって 12 が最小上界です。

### Lean での証明

```lean
example : TextII.SupIn TextII.dvdOrder TextII.B46 TextII.p12 := by
  constructor
  apply (TextII.upper46Iff TextII.p12).mpr
  decide
  intro u hu
  exact (TextII.upper46Iff u).mp hu
```

</details>

## 第40問　上限 12 は集合の元か

上限を求めたので、次はその所属を確かめます。正の自然数どうしが等しいと仮定したとき、`congrArg Subtype.val` で何が分かりますか。

```lean
example : TextII.p12 ∉ TextII.B46 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
集合の元として挙げたのは 4 と 6 の二つです。もし 12 がこの集合に属せば、12 は 4 または 6 に等しいことになり、いずれも矛盾します。

### Lean での証明

```lean
example : TextII.p12 ∉ TextII.B46 := by
  intro h
  unfold TextII.B46 at h
  rcases h with heq | heq
  have hn : (12 : ℕ) = 4 := congrArg Subtype.val heq
  norm_num at hn
  have hn : (12 : ℕ) = 6 := congrArg Subtype.val heq
  norm_num at hn
```

</details>

## 第41問　整除順序で最大元が存在しない例

第39問の上限と第40問の非所属を結び付けて、最大元が存在しないことを示します。第21問で最大元を上限とみなした後、どの一意性を使えばよいでしょうか。

```lean
example : ¬ ∃ m, TextII.GreatestIn TextII.dvdOrder TextII.B46 m := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
最大元があれば、それは上限でもあります。上限は一意であり既に 12 だと求めました。しかし 12 は集合の元ではありません。最大元の所属条件に矛盾するので最大元は存在しません。

### Lean での証明

```lean
example : ¬ ∃ m, TextII.GreatestIn TextII.dvdOrder TextII.B46 m := by
  intro h
  rcases h with ⟨m, hm⟩
  have hs : TextII.SupIn TextII.dvdOrder TextII.B46 m := TextII.greatestSup hm
  have heq : m = TextII.p12 := TextII.supUnique TextII.dvdPartial hs TextII.sup46
  subst m
  exact TextII.p12NotMem hm.1
```

### 第12回のまとめ

#### 最大元・極大元・上限

最大元と極大元はどちらも B の元です。最大元は B のすべての元以上です。極大元には、B の中で自分より真に大きい元がありません。ほかの元と比較できないこともあります。第11問のように全順序ならすべての元と比較できるので、極大元は最大元になります。

上限は上界の中で最小のものです。上限が B に属すれば最大元になり、逆に最大元は必ず上限になります。

#### 上界をどこから選ぶか

- **包含**　`{1, 2, 3}` の真部分集合のうち、二元集合はどれも極大で、最大元はありません。上界も真部分集合に限ると存在しません。冪集合全体から上界を選べば、`{1, 2, 3}` が上限です。
- **実数の順序**　開区間 `(0, 1)` は上限が 1、下限が 0 です。どちらの端点も区間に入らず、最大元も最小元もありません。全順序なので極大元も極小元もありません。
- **整除**　正の自然数の中で `{4, 6}` の上限は 12 です。12 は集合に入らず、最大元はありません。4 と 6 は互いに割り切れず、どちらも極大元です。

#### 排中律を使ったところ

第11・13・17問では `by_cases` で二元が等しいかどうかを分けました。第30・32問では `by_contra` による背理法で上界や下界の不等式を示しました。第11問で最初に比較の向きを分けたときは、全順序の仮定が与える選言を使っています。

第14回も終えたら第15回「像と逆像」へ、第19回も終えたら第27回「構造として数学を見る」へ進めます。

</details>

### 紙で考える課題


正の自然数を整除で順序付けます。`{4, 6}` の極大元は何個ありますか。二つの向きの整除を調べ、最大元が存在しないことと矛盾しない理由を説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

**極大元は 4 と 6 の 2 個で、最大元はありません。**

| 候補 | 極大元である理由 | 最大元になれない理由 |
| --- | --- | --- |
| 4 | 4 は 6 を割り切らないので、4 より真に上の元がありません。 | 6 が 4 を割り切りません。 |
| 6 | 6 は 4 を割り切らないので、6 より真に上の元がありません。 | 4 が 6 を割り切りません。 |

極大性では候補からもう一方への整除を調べ、最大性ではもう一方から候補への整除を調べます。この二元は比較できないので、第11問の全順序の仮定は使えません。台集合を正の自然数全体に取れば 12 が上限ですが、12 は `{4, 6}` の元ではありません。

</details>
