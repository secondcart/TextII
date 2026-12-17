# 第12回　順序関係

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全41問。最大元と極大元、上界と上限を区別することが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World12Supplement.lean)

## 第1問　包含関係は半順序

半順序は反射性・反対称性・推移性です。第10回の独自述語を再利用します。任意の集合の冪集合にも包含関係を制限できます。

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

半順序の三条件は反射性、反対称性、推移性です。整除では符号が違う反例を避けるために正の自然数を使います。

自然数は正の自然数です。第4回で定義した `PosNat` を使用します。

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

半順序の三条件は反射性、反対称性、推移性です。整除では符号が違う反例を避けるために正の自然数を使います。

整数上の整除は反対称的ではありませんでしたが、正の自然数では反対称性が成立します。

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

半順序の三条件は反射性、反対称性、推移性です。整除では符号が違う反例を避けるために正の自然数を使います。

第10回の整除の推移性と同じ構造です。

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

半順序の三条件は反射性、反対称性、推移性です。整除では符号が違う反例を避けるために正の自然数を使います。

三つの性質を組み合わせます。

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

全順序は半順序に比較可能性を加えたものです。`IsTotalRel` は比較可能性だけを表します。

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

最大元は集合の全要素以上の元、極大元は自分より真に上の元がない元です。比較できない二元があると違いが生じます。

最大元は集合に属する必要があります。二つ存在したとして反対称性を使います。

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

最大元は集合の全要素以上の元、極大元は自分より真に上の元がない元です。比較できない二元があると違いが生じます。

最大元の証明の向きを反対にします。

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

最大元は集合の全要素以上の元、極大元は自分より真に上の元がない元です。比較できない二元があると違いが生じます。

極大元は自分より真に大きい元がない元です。最大元の条件より弱い条件です。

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

最大元は集合の全要素以上の元、極大元は自分より真に上の元がない元です。比較できない二元があると違いが生じます。

最大元と極大元の関係の双対です。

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

最大元は集合の全要素以上の元、極大元は自分より真に上の元がない元です。比較できない二元があると違いが生じます。

半順序一般では逆は成り立ちません。比較可能性がどこで必要なのか確認します。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (ht : TextII.IsTotalRel R) (hm : TextII.MaximalIn R B m) : TextII.GreatestIn R B m := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
極大元と任意の元を比較します。極大元のほうが小さい向きしか得られなくても、極大性により両者は等しくなります。ここで全順序性が必要です。

### Lean での証明

```lean
example {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (ht : TextII.IsTotalRel R) (hm : TextII.MaximalIn R B m) : TextII.GreatestIn R B m := by
  classical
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

真部分集合全体 `properSets X` を定義します。元 a を一つ除けば真部分集合になります。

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

包含関係で集合を比べます。元をちょうど一つだけ除いた集合に、さらに元を加える余地があるかを考えてみましょう。

真部分集合をさらに大きくすると、除いた元を加えることになり X 自身になってしまいます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : TextII.MaximalIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) (X \ {a}) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
a を取り除いた集合を X の中でさらに広げるには、a を戻すしかありません。すると X 全体になるので、真部分集合の中では極大です。

### Lean での証明

```lean
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : TextII.MaximalIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) (X \ {a}) := by
  classical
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
  exact ⟨hy, fun h => hyEq (Set.mem_singleton_iff.mp h)⟩
```

</details>

## 第14問　1,2 からなる極大元

包含関係で集合を比べます。元をちょうど一つだけ除いた集合に、さらに元を加える余地があるかを考えてみましょう。

`X3` から 3 を除くと 1,2 だけが残ります。

```lean
example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {3}) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
3 だけを除いた集合を真に大きくしようとすれば、残る 3 を加えるほかありません。それでは全体と一致します。したがって {1,2} は真部分集合の中で極大です。

### Lean での証明

```lean
example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {3}) := by
  apply TextII.omitMaximal
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]
```

</details>

## 第15問　1,3 からなる極大元

包含関係で集合を比べます。元をちょうど一つだけ除いた集合に、さらに元を加える余地があるかを考えてみましょう。

`X3` から 2 を除くと 1,3 だけが残ります。

```lean
example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {2}) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
{1,3} に足せる全体集合の元は 2 だけです。これを加えると全体になります。真部分集合のまま大きくできないので {1,3} は極大です。

### Lean での証明

```lean
example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {2}) := by
  apply TextII.omitMaximal
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]
```

</details>

## 第16問　2,3 からなる極大元

包含関係で集合を比べます。元をちょうど一つだけ除いた集合に、さらに元を加える余地があるかを考えてみましょう。

`X3` から 1 を除くと 2,3 だけが残ります。

```lean
example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {1}) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
{2,3} は 1 を欠くため真部分集合です。これを真に含む部分集合は必ず 1 も含み、全体に一致します。よって {2,3} も極大で、極大元は一つとは限りません。

### Lean での証明

```lean
example : TextII.MaximalIn (fun S T : Set ℕ => S ⊆ T) (TextII.properSets TextII.X3) (TextII.X3 \ {1}) := by
  apply TextII.omitMaximal
  norm_num [TextII.X3, Set.mem_insert_iff, Set.mem_singleton_iff]
```

</details>

## 第17問　台集合を制限すると上界が存在しない

X の真部分集合を台集合とします。異なる二元を除いた二集合をともに含む真部分集合はありません。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {α : Type*} (X : Set α) (a b : α) (hne : a ≠ b) : ¬ ∃ T ∈ TextII.properSets X, X \ {a} ⊆ T ∧ X \ {b} ⊆ T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
別々の一点を除いた二集合の和は X です。両方を含む X の部分集合は X 自身に限られ、真部分集合に限ると上界はありません。

### Lean での証明

```lean
example {α : Type*} (X : Set α) (a b : α) (hne : a ≠ b) : ¬ ∃ T ∈ TextII.properSets X, X \ {a} ⊆ T ∧ X \ {b} ⊆ T := by
  classical
  intro h
  rcases h with ⟨T, hT, haT, hbT⟩
  apply hT.2
  apply Set.Subset.antisymm hT.1
  intro x hx
  by_cases hxa : x = a
  rw [hxa]
  apply hbT
  exact ⟨hxa ▸ hx, fun h => hne (Set.mem_singleton_iff.mp h)⟩
  apply haT
  exact ⟨hx, fun h => hxa (Set.mem_singleton_iff.mp h)⟩
```

</details>

## 第18問　真部分集合全体に最大元はない

包含関係で集合を比べます。元をちょうど一つだけ除いた集合に、さらに元を加える余地があるかを考えてみましょう。

X に異なる二元がある場合、真部分集合全体に最大元は存在しません。 `X3` に適用できます。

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

上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

上界は B の元である必要がありません。上限は上界全体の最小元です。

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

上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

下限は下界全体の最大元です。上限の双対を証明します。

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

上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

最大元なら上限です。この含意には実は半順序性の仮定さえ不要です。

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

上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

上限が集合の元であるという条件を加えます。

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

上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

上限に関する定理の双対です。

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

上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

下限が集合に属するとき最小元です。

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

## 第25問　一点集合二つの上界の条件

本文177ページの例を `Set ℕ` 全体で考えます。台集合は 1,2,3 の冪集合なので、そこでの上界はさらにその部分集合に制限されます。

```lean
example (U : Set ℕ) : TextII.Upper (fun S T : Set ℕ => S ⊆ T) TextII.singletons12 U ↔ (1 ∈ U ∧ 2 ∈ U) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
包含順序の上界 U は {1} と {2} の両方を含む集合です。これは 1 と 2 がともに U に属するという条件と同じです。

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

## 第26問　一点集合二つの上限

上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

上界のうち最小の集合は 1 と 2 だけを含む集合です。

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

## 第27問　確認問題：下界は空集合だけ

上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

本文177ページの確認問題です。二つの一点集合の共通部分は空集合です。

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

## 第28問　確認問題：下限は空集合

上限は上界全体の最小元、下限は下界全体の最大元です。もとの集合への所属が必要なのはどの概念でしょうか。

下界は空集合しか存在しないので、その下限も空集合です。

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

## 第29問　開区間：上界候補より大きい点を作る

端点を含まない区間でも上限や下限は存在します。候補と端点の中点を取ると、より鋭い評価を探せます。

u が負の場合もあるので `max u 0` を使います。中点を選ぶ数学的な理由を考えます。

```lean
example (u : ℝ) (hu : u < 1) : ∃ x ∈ Set.Ioo (0 : ℝ) 1, u < x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
u < 1 なら、0 と u の大きいほうと 1 の中点は開区間内にあり、u を超えます。先に 0 と比べることで u が負の場合も扱えます。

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

端点を含まない区間でも上限や下限は存在します。候補と端点の中点を取ると、より鋭い評価を探せます。

上限 1 は区間に属しません。上界の最小性を反例で確認します。

```lean
example : TextII.SupIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
1 は区間内の任意の数以上です。もし 1 より小さい上界 u があれば、区間内の点から u が正であることが分かり、u と 1 の中点は区間内で u より大きくなります。よって上限は 1 です。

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

端点を含まない区間でも上限や下限は存在します。候補と端点の中点を取ると、より鋭い評価を探せます。

区間 (0,1) は x を 1-x に移しても区間内に残ります。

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

端点を含まない区間でも上限や下限は存在します。候補と端点の中点を取ると、より鋭い評価を探せます。

上限の証明を反転して下限を示します。

```lean
example : TextII.InfIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
区間の各元は正なので 0 は下界です。正の下界があれば、それより小さな正の区間内の点が取れて矛盾します。例えば下界は 1/2 以下なので、その下界の半分を使えます。よって下限は 0 です。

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

## 第33問　冪集合の最大元

冪集合の元は部分集合です。ここでの「以下」を包含と読み替え、空集合・全体集合・一点集合の位置を比べてみましょう。

二元集合の例を一般の集合 X に拡張します。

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

冪集合の元は部分集合です。ここでの「以下」を包含と読み替え、空集合・全体集合・一点集合の位置を比べてみましょう。

空集合は冪集合の元で、すべての元以下にあります。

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

## 第35問　一点集合の包含の補助定理

冪集合の元は部分集合です。ここでの「以下」を包含と読み替え、空集合・全体集合・一点集合の位置を比べてみましょう。

一点集合が冪集合に属する条件を復習します。

```lean
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : ({a} : Set α) ∈ Set.powerset X := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
集合 {a} が X の冪集合に属するには、{a} が X の部分集合であればよい。{a} の任意の元は a に等しく、仮定から a は X の元なので、この包含が成り立つ。

### Lean での証明

```lean
example {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : ({a} : Set α) ∈ Set.powerset X := by
  intro x hx
  have heq : x = a := Set.mem_singleton_iff.mp hx
  subst x
  exact ha
```

</details>

## 第36問　冪集合は全順序でない

冪集合の元は部分集合です。ここでの「以下」を包含と読み替え、空集合・全体集合・一点集合の位置を比べてみましょう。

比較不能な二元を具体的に選びます。二つの一点集合を考えます。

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

順序を「割り切る」と定めると上界は公倍数です。最小上界を調べるには、すべての公倍数を割り切るかを確認します。

整除順序の問題の準備です。最小公倍数の数学的な性質を利用します。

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

## 第38問　上界は12の正の倍数

順序を「割り切る」と定めると上界は公倍数です。最小上界を調べるには、すべての公倍数を割り切るかを確認します。

本問に合わせ台集合を正の自然数にします。0 は上界候補に含まれません。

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

## 第39問　整除順序での上限は12

順序を「割り切る」と定めると上界は公倍数です。最小上界を調べるには、すべての公倍数を割り切るかを確認します。

通常の大小ではなく整除関係における上限です。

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

## 第40問　12は集合に属さない

順序を「割り切る」と定めると上界は公倍数です。最小上界を調べるには、すべての公倍数を割り切るかを確認します。

上限12は元の集合の元ではありません。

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

## 第41問　最大元は存在しない

順序を「割り切る」と定めると上界は公倍数です。最小上界を調べるには、すべての公倍数を割り切るかを確認します。

個別の計算ではなく一般定理を再利用します。最大元、上限、半順序のつながりを確認しましょう。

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

</details>
