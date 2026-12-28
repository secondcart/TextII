# 第29回　発展演習：可算性と濃度

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

平面の二つの座標を一つの実数に記録して、異なる点を区別できるでしょうか。[第20回「非可算集合」](world20.md) から進める全37問です。[第28回「基本演習」](world28.md) とはどちらを先に解いても構いません。

| 問題 | 題材 | 着目する点 |
| --- | --- | --- |
| 第1〜5問 | 直積 | 二つの成分を自由に組み合わせても集合に残りますか。 |
| 第6〜17問 | 商型と像 | どんな入力を同一視すると、像の各元に一つの類が対応しますか。 |
| 第18〜23問 | 有限部分集合 | 可算性を移すために、どちら向きの単射や全射が使えますか。 |
| 第24〜31問 | 実数の比較列 | 一つの有理数で二つの実数を区別できますか。 |
| 第32〜37問 | 平面と直線 | 一本の列から元の二本の列を読み出せますか。 |

第5・23・31・37問の後に、紙で考える課題と解答例があります。[補足教材](../Test/World29Supplement.lean) では商型の別証明、直積の判定、二進表示、比較列の端点、平面から直線への写像の値域を Lean で確かめられます。

第6・14〜16問では第16回の同じ結論を直接使えないようにしています。第37問でも、これから証明する結論をそのまま使うことはできません。

通常の Lean で試すときは次の二行を置きます。第18問の `classical` は、ゲームではあらかじめ用意されている等号判定を補うための一行です。

```lean
import Game.Topics.AdvancedExercises
open Set
```

## 第1問　直積の成分を組み替える

長方形の向かい合う二つの頂点が `S ×ˢ T` に入っていたら、残りの頂点はどうでしょうか。

第9回で学んだ直積の所属条件を使い、一つ目の点の第一成分と二つ目の点の第二成分を組み合わせます。

```lean
example {α β : Type*} (S : Set α) (T : Set β) (a a' : α) (b b' : β) (h : (a,b) ∈ S ×ˢ T) (h' : (a',b') ∈ S ×ˢ T) : (a,b') ∈ S ×ˢ T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`h.1` から `a ∈ S`、`h'.2` から `b' ∈ T` が分かります。直積では、それぞれの条件を満たす成分を自由に組み合わせられます。

### Lean での証明

```lean
example {α β : Type*} (S : Set α) (T : Set β) (a a' : α) (b b' : β) (h : (a,b) ∈ S ×ˢ T) (h' : (a',b') ∈ S ×ˢ T) : (a,b') ∈ S ×ˢ T := by
  exact ⟨h.1, h'.2⟩
```

</details>

## 第2問　対角線上の二点を確かめる

`Bool × Bool` の四点を正方形に並べると、二つの成分が等しい点はどこにありますか。

その二点を集めた集合が `TextII.diagonalTwo` です。`false` を 0、`true` を 1 と読んで位置を確かめましょう。

```lean
example : (false,false) ∈ TextII.diagonalTwo ∧ (true,true) ∈ TextII.diagonalTwo := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`(false, false)` と `(true, true)` は対角線上の二点です。どちらの所属も集合の定義から確かめられます。

### Lean での証明

```lean
example : (false,false) ∈ TextII.diagonalTwo ∧ (true,true) ∈ TextII.diagonalTwo := by
  simp [TextII.diagonalTwo]
```

</details>

## 第3問　対角線から外れる点

第2問の二点から、第1問のように成分を取り替えた点を作ると、対角線上に残りますか。

```lean
example : (false,true) ∉ TextII.diagonalTwo := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`(false, true)` は一方の点とは第二成分が、もう一方の点とは第一成分が異なるので、対角集合に入りません。

### Lean での証明

```lean
example : (false,true) ∉ TextII.diagonalTwo := by
  simp [TextII.diagonalTwo]
```

</details>

## 第4問　直積を作る写像は一般には全射でない

どんな点の集まりも、第一成分の集合と第二成分の集合の直積で表せるでしょうか。

`TextII.productMap` は組 `(S, T)` に `S ×ˢ T` を対応させます。`Bool × Bool` で第1〜3問の結果をつなぎましょう。

```lean
example : ¬ Function.Surjective (TextII.productMap (α := Bool) (β := Bool)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
全射だとすると、対角集合はある `S ×ˢ T` と一致します。`(false, false)` と `(true, true)` が入るので、第1問から `(false, true)` も入ります。これは第3問と矛盾します。

### Lean での証明

```lean
example : ¬ Function.Surjective (TextII.productMap (α := Bool) (β := Bool)) := by
  intro hf
  rcases hf TextII.diagonalTwo with ⟨⟨S,T⟩, h⟩
  change S ×ˢ T = TextII.diagonalTwo at h
  rcases TextII.diagonalTwoMembers with ⟨h00,h11⟩
  rw [← h] at h00 h11
  have h01 := TextII.productCross S T false true false true h00 h11
  rw [h] at h01
  exact TextII.diagonalTwoMissing h01
```

</details>

## 第5問　第一成分が一通りならどの集合も直積になる

第一成分の候補が `()` 一つだけなら、第4問のような反例を作れるでしょうか。

`Unit × β` の部分集合を一つ固定し、第二成分にどの元を許すか考えましょう。

```lean
example (β : Type*) : Function.Surjective (TextII.productMap (α := Unit) (β := β)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`C` に現れる第二成分を `T` に集めると、`C = Set.univ ×ˢ T` です。第一成分を取り替えても同じ点にしかならないため、余分な点が増えません。

### Lean での証明

```lean
example (β : Type*) : Function.Surjective (TextII.productMap (α := Unit) (β := β)) := by
  intro C
  refine ⟨(Set.univ, {b : β | ((), b) ∈ C}), ?_⟩
  ext ⟨a, b⟩
  cases a
  simp only [TextII.productMap, Set.mem_prod, Set.mem_ofPred_eq]
  simp
```

</details>

### 紙で考える課題

`Bool × Bool` の部分集合は全部で 16 個あります。`S ×ˢ T` と書けるものは何個でしょうか。空集合を重複して数えないようにし、直積で書けないものをすべて挙げてください。

<details>
<summary>紙の課題の解答例を開く</summary>

**空集合になる場合を先にまとめます**

`false` を 0、`true` を 1 と読み、例えば `01` は点 `(false, true)` を表すとします。一方の集合が空なら、もう一方が何であっても直積は空です。空でない直積なら、その第一成分をすべて集めると $S$ が、第二成分をすべて集めると $T$ が復元できます。したがって異なる組が同じ空でない直積を作ることはありません。

$S$ と $T$ はそれぞれ `{0}`、`{1}`、`{0, 1}` の 3 通りです。空集合も含めると **$1+3\times3=10$ 個**です。

| 点の数 | 部分集合の数 | 直積で書ける数 | 直積で書けない集合の一覧 |
| ---: | ---: | ---: | --- |
| 0 | 1 | 1 | なし |
| 1 | 4 | 4 | なし |
| 2 | 6 | 4 | `{00, 11}`、`{01, 10}` |
| 3 | 4 | 0 | `{01, 10, 11}`、`{00, 10, 11}`、`{00, 01, 11}`、`{00, 01, 10}` |
| 4 | 1 | 1 | なし |

残る **6 個**では、どれも第一成分と第二成分に 0 と 1 が両方現れます。直積なら四点がすべてそろうはずなので、どれも直積にはなりません。

</details>

## 第6問　商型の代表元に対する計算規則

同値な入力を一つにまとめたとき、代表元 `a` の類で写像の値はどう計算できるでしょうか。

第16回の `TextII.projection s` は元をその同値類に送り、`TextII.descend s f h` は類に値を割り当てます。`h` はその値が代表元によらないことを保証します。今回は第16回第13問の計算規則を定義から確かめます。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`a` の類での値は `f a` です。この計算規則のおかげで、商型の元を代表元で表せば、元の写像についての等式に戻れます。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  rfl
```

</details>

## 第7問　商型上の単射性から同値関係を得る

`f a = f b` のとき、`a` と `b` が同じ類に入ることは、商型上の単射性から分かるでしょうか。

画面の `s a b` は `s.r a b` と同じ同値関係を表します。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Injective (TextII.descend s f h)) : ∀ a b : α, f a = f b → s.r a b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
同じ出力を与える二つの類は、単射性により一致します。したがって、その代表元 `a` と `b` は同値です。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Injective (TextII.descend s f h)) : ∀ a b : α, f a = f b → s.r a b := by
  intro a b hab
  have he : TextII.descend s f h (TextII.projection s a) = TextII.descend s f h (TextII.projection s b) := hab
  have hq := hf he
  exact Quotient.exact hq
```

</details>

## 第8問　代表元の同値性から商型上の単射性を導く

第7問の逆を示すには、商型の二元をどのように元の型に戻せばよいでしょうか。

第16回第12問で、射影 `TextII.projection s` が全射であることを示しました。これを使うと、いま比べたい類の代表元を取り出せます。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : ∀ a b : α, f a = f b → s.r a b) : Function.Injective (TextII.descend s f h) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの類の代表元を `a, b` とします。類での値が等しければ `f a = f b` なので、仮定から二元は同値です。よって元の二つの類は一致します。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : ∀ a b : α, f a = f b → s.r a b) : Function.Injective (TextII.descend s f h) := by
  intro x y hxy
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rcases TextII.projectionSurjective s y with ⟨b,hb⟩
  rw [← ha, ← hb] at hxy
  rw [← ha, ← hb]
  exact Quotient.sound (hf a b hxy)
```

</details>

## 第9問　商型上の単射性の必要十分条件

`f` の値が代表元によらないという条件 `h` に、どの向きの含意を加えると商型上で単射になりますか。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Injective (TextII.descend s f h) ↔ (∀ a b : α, f a = f b → s.r a b) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
仮定 `h` は、同じ類の元が同じ値に移ることを保証します。第7・8問によれば、商型上で単射になる必要十分条件は、同じ値に移る元が必ず同じ類に入ることです。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Injective (TextII.descend s f h) ↔ (∀ a b : α, f a = f b → s.r a b) := by
  constructor
  exact TextII.descendInjForward s f h
  exact TextII.descendInjBackward s f h
```

</details>

## 第10問　商型上の全射性から元の全射性

商型上の写像がある値に届くなら、元の写像でもその値に届くでしょうか。

第8問で使った代表元の取り出し方を、今度は原像探しに使います。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective (TextII.descend s f h)) : Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`y` に移る類を一つ取り、その代表元を `a` とします。第6問により `f a = y` です。どの出力にも元の型で原像が見つかります。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective (TextII.descend s f h)) : Function.Surjective f := by
  intro y
  rcases hf y with ⟨x,hx⟩
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rw [← ha] at hx
  exact ⟨a,hx⟩
```

</details>

## 第11問　商型上の全射性の必要十分条件

第10問とは逆に、`f a = y` が分かっているときは、どの類が `y` に移りますか。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Surjective (TextII.descend s f h) ↔ Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
商型で原像があれば、その代表元を元の写像の原像にできます。逆に、元の写像の原像があれば、その類が商型での原像です。したがって二つの全射性は同値です。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Function.Surjective (TextII.descend s f h) ↔ Function.Surjective f := by
  constructor
  exact TextII.descendSurjForward s f h
  exact TextII.descendSurjective s f h
```

</details>

## 第12問　商型を経由しても像は変わらない

全射でない写像でも、商型を通す前後で到達できる値の集合は一致するでしょうか。

第11問で原像を取り替えた議論を、像に入る値ごとに試します。

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Set.range (TextII.descend s f h) = Set.range f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
代表元から類へ、類から代表元へと原像を取り替えても、出力は変わりません。この議論は値ごとにできるので、終域全体を覆うという仮定は不要です。

### Lean での証明

```lean
example {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Set.range (TextII.descend s f h) = Set.range f := by
  ext y
  constructor
  intro hy
  rcases hy with ⟨x,hx⟩
  rcases TextII.projectionSurjective s x with ⟨a,ha⟩
  rw [← ha] at hx
  exact ⟨a,hx⟩
  intro hy
  rcases hy with ⟨a,ha⟩
  exact ⟨TextII.projection s a,ha⟩
```

</details>

## 第13問　像での等号を代表元の同値性に戻す

`f` が同じ値を取る元を一つの類にまとめると、像の中での等号から何が読み取れるでしょうか。

`TextII.fiberSetoid f` の同値条件は `f a = f b` です。`TextII.toRange f a` は、値 `f a` に像に入ることの証明を添えたものです。

```lean
example {α β : Type*} (f : α → β) (a b : α) (h : TextII.toRange f a = TextII.toRange f b) : (TextII.fiberSetoid f).r a b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Subtype.val` を適用すると `f a = f b` が残ります。これが `TextII.fiberSetoid f` で二元が同値になる条件です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (a b : α) (h : TextII.toRange f a = TextII.toRange f b) : (TextII.fiberSetoid f).r a b := by
  exact congrArg Subtype.val h
```

</details>

## 第14問　単射の条件を商集合から像への写像に使う

第13問で得た条件を第9問に当てはめると、商集合から像への写像の何が分かるでしょうか。

第16回の単射性の結論を直接使わず、関係に `TextII.fiberSetoid f`、写像に `TextII.toRange f` を指定して証明します。

```lean
example {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
像で値が一致する二元は同じ類に入ります。第9問の条件を満たすので、異なる類が同じ値に移ることはありません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  apply (TextII.descendInjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  intro a b h
  exact TextII.reviewRangeFiber f a b h
```

</details>

## 第15問　全射の条件を商集合から像への写像に使う

第14問と同じ写像の全射性を、第11問でどの写像の全射性に帰着できるでしょうか。

終域を `Set.range f` に絞ったことがここで効きます。第16回の商集合上の全射性は使わずに進めましょう。

```lean
example {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
像の元には必ず元の型に原像があります。その原像の類を取れば、商集合からも同じ値に届きます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  apply (TextII.descendSurjIff (TextII.fiberSetoid f) (TextII.toRange f) (TextII.toRangeRespect f)).mpr
  exact TextII.toRangeSurjective f
```

</details>

## 第16問　商型から像への全単射

第14・15問のどちらが「一つの値に二つの類が対応しない」ことを、どちらが「すべての値に届く」ことを保証していますか。

第16回の結論を直接使わず、今回の二つの判定条件から得た結果を組み合わせましょう。

```lean
example {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第14問の単射性により、像の元に対応する類は高々一つです。第15問の全射性により、そのような類が少なくとも一つあります。したがって各値にはちょうど一つの類が対応します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  constructor
  exact TextII.reviewQuotientRangeInj f
  exact TextII.reviewQuotientRangeSurj f
```

</details>

## 第17問　商型と像の全単射は代表元の値を保つ

第16問の全単射を逆写像付きの `Equiv` にまとめても、代表元 `a` の類の行き先は変わらないでしょうか。

`TextII.quotientRangeEquiv f` は `Equiv.ofBijective` で作った対応です。像の元から `.val` で値を取り出して比べます。

```lean
example {α β : Type*} (f : α → β) (a : α) : (TextII.quotientRangeEquiv f (TextII.projection (TextII.fiberSetoid f) a)).val = f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
順方向は `TextII.quotientToRange f` のままなので、値は `f a` です。第16問での全単射性の証明に対し、逆写像を備えた `Equiv` にする段階で Lean の `Equiv.ofBijective` は古典的選択を使います。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (a : α) : (TextII.quotientRangeEquiv f (TextII.projection (TextII.fiberSetoid f) a)).val = f a := by
  rfl
```

</details>

## 第18問　リストから有限集合への全射

`[1, 3, 1]` と `[3, 1]` から順序と重複を忘れると、同じ有限集合になります。逆に、どの有限集合にも元になるリストがありますか。

`TextII.listToFiniteSet` は `List α` を `Finset α` に変える写像です。全射性を示すには、一通りでも並べ方が見つかれば十分です。

```lean
example (α : Type*) : Function.Surjective (TextII.listToFiniteSet (α := α)) := by
  classical
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`S.toList` を有限集合に戻すと `S` が得られます。任意の型での実装では、リストへの並べ方の選択や重複を除くための等号判定に古典論理を使っています。

### Lean での証明

```lean
example (α : Type*) : Function.Surjective (TextII.listToFiniteSet (α := α)) := by
  classical
  intro S
  refine ⟨S.toList, ?_⟩
  exact Finset.toList_toFinset S
```

</details>

## 第19問　可算型の有限列全体は可算

元に自然数で番号を振れるなら、長さの違うリストをまとめても番号を振れるでしょうか。

```lean
example (α : Type*) [Countable α] : Countable (List α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
長さを固定すると、リストは可算集合の有限個の直積と対応します。長さは自然数なので、これらを合わせても可算です。Lean では `infer_instance` が `Countable (List α)` の既存の証明を見つけます。

### Lean での証明

```lean
example (α : Type*) [Countable α] : Countable (List α) := by
  infer_instance
```

</details>

## 第20問　可算型から作る Finset 全体は可算

第19問の可算性は、第18問の写像で異なるリストが同じ集合に移っても保たれるでしょうか。

```lean
example (α : Type*) [Countable α] : Countable (Finset α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どの有限集合にも、もとになるリストが少なくとも一つあります。可算なリストをすべて変換すれば、同じ有限集合が何度現れても漏れはありません。

### Lean での証明

```lean
example (α : Type*) [Countable α] : Countable (Finset α) := by
  letI : Countable (List α) := TextII.reviewListCountable α
  exact (TextII.listToFiniteSetSurj α).countable
```

</details>

## 第21問　Finset に変えてから元の部分集合に戻す

`Set α` の元に有限性の証明を添えたものを `Finset α` に変えると、所属する元は変わるでしょうか。

`TextII.FiniteSubsets α` の元 `S` は集合 `S.val` と証明 `S.property` の組です。`TextII.finiteSubsetToFinset` はその証明を使って有限集合を作ります。

```lean
example {α : Type*} (S : TextII.FiniteSubsets α) : (TextII.finiteSubsetToFinset S : Set α) = S.val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`S.property.toFinset` を集合として読むと `S.val` が戻ります。有限であることの証明を使って表し方を変えても、所属条件は同じです。

### Lean での証明

```lean
example {α : Type*} (S : TextII.FiniteSubsets α) : (TextII.finiteSubsetToFinset S : Set α) = S.val := by
  exact Set.Finite.coe_toFinset S.property
```

</details>

## 第22問　有限部分集合から Finset への単射

第21問で元の集合を復元できたことから、変換の単射性をどう示せるでしょうか。

`SetLike.coe` は、ここでは `Finset α` を `Set α` として読む操作です。画面の `↑S` のような型変換を、等式の両辺に適用できます。

```lean
example (α : Type*) : Function.Injective (TextII.finiteSubsetToFinset (α := α)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
変換結果が等しければ、集合に戻した結果も等しくなります。有限部分集合の等号には、元の集合が一致することを示せば十分です。

### Lean での証明

```lean
example (α : Type*) : Function.Injective (TextII.finiteSubsetToFinset (α := α)) := by
  intro S T h
  apply Subtype.ext
  have he := congrArg SetLike.coe h
  rw [TextII.finiteSubsetRoundtrip S, TextII.finiteSubsetRoundtrip T] at he
  exact he
```

</details>

## 第23問　有限部分集合全体は可算

第20問の `Finset α` の可算性を、有限部分集合全体へ移すには、第22問の単射をどの向きに使えばよいでしょうか。

```lean
example (α : Type*) [Countable α] : Countable (TextII.FiniteSubsets α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
可算なリスト全体から `Finset α` への全射があるので、`Finset α` は可算です。さらに、有限部分集合全体からそこへの単射があります。行き先の番号を使えば、異なる有限部分集合には異なる番号が付きます。

### Lean での証明

```lean
example (α : Type*) [Countable α] : Countable (TextII.FiniteSubsets α) := by
  letI : Countable (Finset α) := TextII.reviewFinsetCountable α
  exact (TextII.finiteSubsetToFinsetInj α).countable
```

</details>

### 紙で考える課題

自然数の有限部分集合 `S` に、各 `a ∈ S` について `2^a` を足した数を対応させます。空集合には 0 を対応させます。これが全単射になる理由を、二進表示を使って説明してください。第20回第44問で扱った冪集合全体との違いは何でしょうか。

<details>
<summary>紙の課題の解答例を開く</summary>

**自然数の各桁を、所属の記録に使います**

$$
c(S)=\sum_{a\in S}2^a
$$

$S$ は有限なので、この和は自然数です。例えば $c(\varnothing)=0$、$c(\{0,2,3\})=1+4+8=13$ です。13 の二進表示は $1101$ で、右端を位置 0 とすると、1 の位置が元の集合と一致します。

- **単射性**　異なる有限部分集合 $S,T$ で所属が初めて異なる位置を $k$ とします。$2^{k+1}$ で割った余りを比べます。位置 $k$ より上の項はすべて消え、下の項は共通です。位置 $k$ で片方だけに $2^k$ が加わるので、余りが異なります。
- **全射性**　任意の自然数を 2 で割って商をさらに 2 で割り、商が 0 になるまで余りを順に記録します。正の数では商が毎回小さくなるので、1 が現れる位置は有限個です。その位置の集合を $S$ とすれば、各段階の「元の数は商の 2 倍に余りを足したもの」という式から $c(S)$ は出発した数に戻ります。出発点が 0 なら空集合を使います。

こうして有限部分集合全体と自然数全体が一対一に対応します。一方、[第20回第44問](world20.md) の冪集合全体には、例えば偶数全体も含まれます。偶数の位置すべてに 1 を立てると、有限桁の二進表示には収まりません。すべての部分集合をどんな方法でも列挙しきれないことは、第20回の対角線論法から分かります。

</details>

## 第24問　実数直線から実数平面への単射

平面と直線を比べるには、まず直線上の点をどこに並べると、元の位置を読み戻せるでしょうか。

`TextII.lineToPlane` は `x` を `(x, 0)` に送ります。あとで逆向きの単射と組み合わせます。

```lean
example : Function.Injective TextII.lineToPlane := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`(x, 0) = (y, 0)` なら、第一成分を読むだけで `x = y` です。これで直線から平面への単射ができました。

### Lean での証明

```lean
example : Function.Injective TextII.lineToPlane := by
  intro x y h
  exact congrArg Prod.fst h
```

</details>

## 第25問　有理数の列挙の存在

平面から直線へ向かうために、一つの実数をたくさんの有理数と比べます。すべての有理数に順に出会える列はあるでしょうか。

第19回第36問で、空でない型について可算性と列挙の存在を結び付けました。

```lean
example : ∃ e : ℕ → ℚ, Function.Surjective e := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有理数全体は空でなく可算なので、自然数から有理数への全射が存在します。ここで必要なのは全射の存在です。具体的にどの列を使うかは次で決めます。

### Lean での証明

```lean
example : ∃ e : ℕ → ℚ, Function.Surjective e := by
  exact (TextII.countableIffEnumeration ℚ).mp TextII.rationalsCountable
```

</details>

## 第26問　選んだ有理数の列挙は全射

第25問の存在証明から一つの列を固定したら、どの有理数もそこに現れるという保証はどこにありますか。

`TextII.ratEnum` を `Classical.choose TextII.reviewRatEnumeration` と定めます。列の順番を決める公式は与えていません。

```lean
example : Function.Surjective TextII.ratEnum := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Classical.choose` で全射を一つ選び、`Classical.choose_spec` でその全射性を得ました。以後はどの実数を調べるときも同じ列を使います。

### Lean での証明

```lean
example : Function.Surjective TextII.ratEnum := by
  exact Classical.choose_spec TextII.reviewRatEnumeration
```

</details>

## 第27問　異なる実数の間に現れる列挙の添字

二つの実数の間にある有理数を、第26問の列の中で見つけられるでしょうか。

実数の間に有理数があるという稠密性は、Mathlib の `exists_rat_btwn` を使います。第19回第46問で考えた有理数どうしの間隔から、両端を実数に広げた形です。

```lean
example {x y : ℝ} (hxy : x < y) : ∃ n : ℕ, x < (TextII.ratEnum n : ℝ) ∧ (TextII.ratEnum n : ℝ) < y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
稠密性で有理数を見つけ、全射性でその番号を見つけました。その番号で二つの実数を同じ有理数と比べられます。

### Lean での証明

```lean
example {x y : ℝ} (hxy : x < y) : ∃ n : ℕ, x < (TextII.ratEnum n : ℝ) ∧ (TextII.ratEnum n : ℝ) < y := by
  rcases exists_rat_btwn hxy with ⟨q,hx,hy⟩
  rcases TextII.ratEnumSurj q with ⟨n,hn⟩
  refine ⟨n, ?_⟩
  rw [hn]
  exact ⟨hx,hy⟩
```

</details>

## 第28問　比較列で false になる位置

位置 `n` の有理数が `x` とちょうど等しければ、どちらのビットが記録されるでしょうか。

比較列 `ψ(x)` を `TextII.psi x` と書きます。位置 `n` には、`TextII.ratEnum n` が `x` より小さいときに `true`、それ以外のときに `false` を置きます。

```lean
example (x : ℝ) (n : ℕ) (h : ¬ (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = false := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`q < x` が成り立たない位置では `false` です。`q = x` でも不等式は成り立ちません。Lean は実数の大小の判定を古典論理で補うので、この定義から任意の実数を比較する計算手順が得られるわけではありません。

### Lean での証明

```lean
example (x : ℝ) (n : ℕ) (h : ¬ (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = false := by
  simp [TextII.psi, h]
```

</details>

## 第29問　比較列で true になる位置

第28問と同じ位置で、今度は比較する有理数が `x` より小さいと分かっています。どのビットになりますか。

```lean
example (x : ℝ) (n : ℕ) (h : (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有理数が `x` より小さければ、その位置は `true` です。同じ有理数が何度現れても、比較の答えは変わりません。

### Lean での証明

```lean
example (x : ℝ) (n : ℕ) (h : (TextII.ratEnum n : ℝ) < x) : TextII.psi x n = true := by
  simp [TextII.psi, h]
```

</details>

## 第30問　異なる実数は比較列で区別できる

`x < y` のとき、二つの比較列の違いを一か所で示すにはどこを調べればよいでしょうか。

第27問で得た位置に、第28・29問のビットの読み方を当てはめましょう。

```lean
example {x y : ℝ} (hxy : x < y) : TextII.psi x ≠ TextII.psi y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x < q < y` を満たす有理数 `q` の位置で、`ψ(x)` の値は `false`、`ψ(y)` の値は `true` です。したがって二本の列は異なります。

### Lean での証明

```lean
example {x y : ℝ} (hxy : x < y) : TextII.psi x ≠ TextII.psi y := by
  intro h
  rcases TextII.ratIndexBetween hxy with ⟨n,hx,hy⟩
  have hb : TextII.psi x n = TextII.psi y n := congrFun h n
  have h0 := TextII.psiBitFalse x n (not_lt_of_ge (le_of_lt hx))
  have h1 := TextII.psiBitTrue y n hy
  exact Bool.noConfusion (h0.symm.trans (hb.trans h1))
```

</details>

## 第31問　有理数との比較列は実数を区別する

第30問では小さい実数を先に置きました。大小がまだ分からない二つの実数にも使えるでしょうか。

```lean
example : Function.Injective TextII.psi := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
大小に差があれば第30問で列を区別できるので、列が同じなら二つの実数は等しくなります。ここでは実数の順序の三分律を使いました。間の有理数は、違いを示すのに一つ見つかれば十分です。

### Lean での証明

```lean
example : Function.Injective TextII.psi := by
  intro x y h
  rcases lt_trichotomy x y with hlt | heq | hgt
  exact False.elim (TextII.psiNeOfLt hlt h)
  exact heq
  exact False.elim (TextII.psiNeOfLt hgt h.symm)
```

</details>

### 紙で考える課題

紙の上で、`0, 1, −1, 1/2, 2/5, 1/3` から始まる有理数の列挙を使います。`1/3` と `1/2` の比較列を最初の 6 項まで書き、初めて違う位置を求めてください。一般に `x < y` のとき、どの有理数でビットが異なるでしょうか。両端も調べてください。

<details>
<summary>紙の課題の解答例を開く</summary>

**等号の位置に注目します**

指定した 6 項の後に、すべての有理数を含む列を続けます。重複して構いません。ここでの順序は計算用の一例です。第26問で選んだ `TextII.ratEnum` の具体的な順序は指定されていません。

ビットは $q_n < x$ のとき 1、それ以外のとき 0 です。

| 位置 $n$ | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 有理数 $q_n$ | 0 | 1 | −1 | 1/2 | 2/5 | 1/3 |
| ψ(1/3) | 1 | 0 | 1 | 0 | 0 | 0 |
| ψ(1/2) | 1 | 0 | 1 | 0 | 1 | 1 |

最初に違うのは **位置 4** です。$1/3<2/5<1/2$ なので、小さい側は 0、大きい側は 1 になります。

一般に $x<y$ なら、違うビットが出る条件は **$x\le q_n<y$** です。$q_n=x$ でもビットは 0 と 1 に分かれます。$q_n=y$ では両方 0 です。この表でも位置 5 は下端、位置 3 は上端です。位置 4 と 5 を入れ替えれば、最初の違いを作るのは下端です。第30問では、端点が有理数かどうかに関係なく見つかる開区間内の有理数を使いました。

</details>

## 第32問　偶数添字から第一の列を復元する

二本の列を一本に交互に並べたとき、第一の列の位置 `n` はどこに移るでしょうか。

`TextII.interleave p` は位置を 2 で割り、余りで元の列を、商でその列の中の位置を決めます。先頭の番号は 0 です。

```lean
example (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n) = p.1 n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
位置 `2 * n` の余りは 0、商は `n` です。偶数位置だけを読めば、第一の列が順番どおりに戻ります。

### Lean での証明

```lean
example (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n) = p.1 n := by
  have hm : (2 * n) % 2 = 0 := by omega
  have hd : (2 * n) / 2 = n := by omega
  simp [TextII.interleave, hm, hd]
```

</details>

## 第33問　奇数添字から第二の列を復元する

第32問で読まなかった奇数位置には、第二の列のどの成分が入るでしょうか。

```lean
example (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n + 1) = p.2 n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
位置 `2 * n + 1` の余りは 1、商は `n` です。奇数位置だけを読めば、第二の列を一つも飛ばさずに復元できます。

### Lean での証明

```lean
example (p : TextII.BitSeq × TextII.BitSeq) (n : ℕ) : TextII.interleave p (2 * n + 1) = p.2 n := by
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  simp [TextII.interleave, hm, hd]
```

</details>

## 第34問　無限列の交互配置は単射

交互に並べた結果が等しければ、もとの二本もそれぞれ等しいでしょうか。

組の等号を成分に分けたあと、各列を任意の位置で比べます。

```lean
example : Function.Injective TextII.interleave := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
偶数位置で第一の列を、奇数位置で第二の列を復元できます。交互に並べた結果から元の組が決まるので、この操作は単射です。

### Lean での証明

```lean
example : Function.Injective TextII.interleave := by
  intro p q h
  apply Prod.ext
  funext n
  have he := congrFun h (2 * n)
  rw [TextII.interleaveEven p n, TextII.interleaveEven q n] at he
  exact he
  funext n
  have he := congrFun h (2 * n + 1)
  rw [TextII.interleaveOdd p n, TextII.interleaveOdd q n] at he
  exact he
```

</details>

## 第35問　二つの実数を比較列の組へ送る単射

平面の二点のうち一方の座標だけが違うとき、比較列の組でその違いは分かるでしょうか。

`TextII.psiPair` は横座標と縦座標に、それぞれ第31問の `TextII.psi` を適用します。

```lean
example : Function.Injective TextII.psiPair := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
比較列の組が等しいなら、それぞれの列が等しいので、第31問から対応する座標が一致します。したがって平面の二点も一致します。

### Lean での証明

```lean
example : Function.Injective TextII.psiPair := by
  intro p q h
  apply Prod.ext
  apply TextII.psiInj
  exact congrArg Prod.fst h
  apply TextII.psiInj
  exact congrArg Prod.snd h
```

</details>

## 第36問　実数平面から実数直線への単射

二本の比較列を一本にまとめ、さらに一つの実数にしても、平面の二点を区別できるでしょうか。

`TextII.planeToLine` は第35問の比較列の組に第34問の交互配置を施し、最後に第20回第30問で単射性 `TextII.ternaryInj` を示した三進級数で実数を作ります。

```lean
example : Function.Injective TextII.planeToLine := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
三進級数の単射性で一本の列が決まり、交互配置の単射性で二本の列が決まり、比較列の単射性で二つの座標が決まります。こうして平面から直線への単射ができました。

### Lean での証明

```lean
example : Function.Injective TextII.planeToLine := by
  intro p q h
  apply TextII.psiPairInj
  apply TextII.interleaveInj
  apply TextII.ternaryInj
  exact h
```

</details>

## 第37問　実数平面と実数直線の濃度は等しい

第36問の単射が直線のすべての点に届かなくても、平面と直線の濃度は比べられるでしょうか。

第24問では逆向きの単射を作りました。第18回の Schröder–Bernstein の定理に必要な仮定と、今そろっている二つの結果を見比べましょう。

```lean
example : Nonempty ((ℝ × ℝ) ≃ ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
平面の各点を二本の比較列にし、交互に並べて三進級数で表すと、直線への単射が得られます。逆向きには `x` を `(x, 0)` に送れます。Schröder–Bernstein の定理により全単射が存在します。Lean では `Equiv.ofBijective` を使い、逆写像を備えた対応として取り出しました。

### Lean での証明

```lean
example : Nonempty ((ℝ × ℝ) ≃ ℝ) := by
  rcases TextII.schroederBernstein _ _ TextII.planeToLineInj TextII.lineToPlaneInj with ⟨g,hg⟩
  exact ⟨Equiv.ofBijective g hg⟩
```

### 途中結果に名前を付ける場合

二つの単射に Schröder–Bernstein の定理を適用すると、全単射が存在すると分かります。`hbij` はその存在の証明です。`rcases` で写像 `g` と全単射性 `hg` を取り出すと、`Equiv.ofBijective` が使えます。

上の証明の `rcases` の一行を、次の二行に置き換えられます。

```lean
have hbij := TextII.schroederBernstein _ _ TextII.planeToLineInj TextII.lineToPlaneInj
rcases hbij with ⟨g, hg⟩
```


### 第29回のまとめ

#### 平面と直線の点は一対一に対応します

横軸に直線を置けば、直線から平面への単射ができます。逆向きには、二つの座標をそれぞれ有理数との比較列にして、二本の列を交互に並べ、第20回の三進級数で一つの実数にしました。異なる座標は間にある有理数で区別でき、元の列は偶数位置と奇数位置から読み戻せます。

この三進級数の値は `[0, 1]` に収まるので、`TextII.planeToLine` 自体は全射になりません。それでも両方向の単射がそろえば、第18回の Schröder–Bernstein の定理から全単射の存在が分かります。ここで比べたのは点の濃度です。距離や連続性を保つという結論は含みません。

#### 直積にすると何が増えるか

直積では二点の第一成分と第二成分を自由に組み合わせられます。対角線上の二点だけを残したいのに、座標の候補を別々に集めて直積を作ると、対角線の外の点まで入ってしまいます。

#### 商を通しても残る情報

同値な入力で同じ値を取る写像を考えました。商型上で単射になる必要十分条件は、逆に同じ値を取る入力が必ず同値であることです。全射性は商型を通す前後で変わりません。同じ値の入力を一つの類にまとめ、終域を像に絞ると、第16回の「商集合と像の全単射」が得られます。

#### 有限部分集合を数える

可算な型のリスト全体から `Finset` へは全射があり、有限部分集合全体から `Finset` へは単射があります。この二つの向きを使い分けて有限部分集合全体の可算性を示しました。自然数の部分集合をすべて許すと、第20回の対角線論法により非可算になります。

#### 排中律と選択

第25問で有理数の列挙の存在を示し、第26問では `Classical.choose` で一つ選んだ列の全射性を確認しました。第19回第56問のように列挙を式で指定すれば、この選択を省けます。比較列 `ψ` の定義と第31問の `lt_trichotomy` では実数の大小を扱いました。任意の実数を比べる一般の計算手順はなく、Lean の実数の順序には古典論理が使われています。

第18問でも任意の型の等号判定を古典論理で補いました。第17・37問で全単射から逆写像を作る `Equiv.ofBijective` は古典的選択を使います。これらはこの実装での使い方です。

#### TextII を終えて

「どの入力にも」「ある入力が」という量化の読み分けから、単射と全射を使って無限集合の大きさを比べるところまで来ました。最後に、平面から直線への単射の証明を逆にたどってみてください。一つの実数の等号から、二つの座標の等号まで、どの段階で何を読み戻せたでしょうか。

</details>

### 紙で考える課題

`ℝ × ℝ` から二本の二値列、一本の二値列、実数へと進む図を描き、各段階で異なる入力を区別できる理由を書いてください。`TextII.planeToLine` が全射でないことを示し、それでも全単射の存在が言える理由を説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

**平面から直線への単射を、右から左へ読み戻します**

![平面の点を二本の比較列にし、偶数位置と奇数位置に交互に置いて、三進級数で直線上に移す図](world29-plane.svg)

| 段階 | 異なる入力が同じ出力にならない理由 |
| --- | --- |
| `TextII.psiPair` で二つの座標を比較列に変える | 二点が違えば少なくとも一つの座標が違います。その間の有理数を使えば、その座標の比較列に違いが現れます。 |
| `TextII.interleave` で一本にする | 偶数位置と奇数位置を別々に読むと、二本の列をそのまま復元できます。 |
| `TextII.ternary` で実数に移す | 三進の桁には 0 と 2 を使います。先頭が違うと値は $[0,1/3]$ と $[2/3,1]$ に分かれます。先頭が同じならその寄与を引き、残りを 3 倍すれば次の桁を比べられます。これは[第20回第30問](world20.md)の単射性です。 |

以上で、合成 `TextII.planeToLine` は単射です。ただし、第20回第18問から値は常に $[0,1]$ に入ります。例えば $-1$ の原像がないため、この写像は全射ではありません。

一方、第24問の $x\mapsto(x,0)$ は直線から平面への単射です。[第18回第26問](world18.md)の Schröder–Bernstein の定理は、この二つの単射を材料に**全単射の存在**を保証します。得られる全単射と `TextII.planeToLine` は異なる写像です。どちらの向きの単射も、あらかじめ全射である必要はありません。

</details>
