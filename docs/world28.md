# 第28回　基本演習

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

「すべての集合で等式が成り立つ」と書かれていたら、どの集合を試しますか。役に立つ例を選ぶこと、番号から入力を復元すること、反例で主張の限界を調べることを練習します。

| 問題 | 題材 | 考えること |
| --- | --- | --- |
| 第1〜4問 | 集合と量化 | 何を仮定し、何を選べますか。 |
| 第5〜12問 | 像・逆像・同値類 | 集合の等号から元の情報をどう取り出しますか。 |
| 第13〜20問 | 正の自然数とビット | 偶奇を使って入力を復元できますか。 |
| 第21〜30問 | 有限列と無限列 | 符号化と列の帰納法はどう結び付きますか。 |
| 第31〜34問 | 対角線と商集合 | 矛盾を導くには何を代入し、類を比べるには何を計算しますか。 |
| 第35〜39問 | 整数の符号反転 | 加法と順序のどちらを保ちますか。 |

第11・20・29問には、紙で考える課題と個別に開ける解答例があります。[補足教材](../Test/World28Supplement.lean) では、反例、整数の番号との対応、符号化の全射性を Lean でも確かめます。

第5・8・9・31・32・39問では、ゴールと同じ結論を直接与える定理をその問題に限って無効にしています。第31問では、全射の不存在から全単射を排除するところを自分で示します。

以下の証明を通常の Lean で試すときは、初めに次の二行を置きます。

```lean
import Game.Topics.BasicExercises
open Set
```

## 第1問　共通部分と差集合の括弧を移す

`B` から `C` を除いて `A` との共通部分を取るとき、`C` を除く操作を最後に回してもよいでしょうか。元を一つ固定して、三つの所属条件がどうまとまるか比べましょう。

```lean
example {α : Type*} (A B C : Set α) : A ∩ (B \ C) = (A ∩ B) \ C := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
左辺の元は `A` と `B` に属し、`C` には属しません。最初の二条件をまとめると `A ∩ B` の元であり、そこから `C` を除いても残ります。逆に右辺の元は、`A` に属し、かつ `B` に属して `C` に属さないので、左辺にも入ります。

### Lean での証明

```lean
example {α : Type*} (A B C : Set α) : A ∩ (B \ C) = (A ∩ B) \ C := by
  ext x
  constructor
  intro hx
  rcases hx with ⟨ha, hb, hc⟩
  exact ⟨⟨ha, hb⟩, hc⟩
  intro hx
  rcases hx with ⟨⟨ha, hb⟩, hc⟩
  exact ⟨ha, hb, hc⟩
```

</details>

## 第2問　実数には最大元がない

どんな実数を指定されても、それより大きい実数を一つ返せますか。`∀` と `∃` の順に注目して、入力を使った選び方を考えましょう。

```lean
example : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の実数 `x` に対し、例えば `y = x + 1` と取ります。`y − x = 1 > 0` なので `x < y` です。どの実数にもそれより大きい実数があるため、実数全体には最大元がありません。

### Lean での証明

```lean
example : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  use x + 1
  linarith
```

</details>

## 第3問　より小さい正の実数の存在

第2問では上に制限がありませんでした。今度は、与えられた正の実数 `ε` と `0` の間に必ず一つ実数を選べますか。

```lean
example : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 < y ∧ y < ε := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`ε > 0` が与えられたら、例えば `ε / 2` を取ります。この数は正で、`ε` から引いた差も `ε / 2 > 0` です。したがって二つの端点の間にあります。

### Lean での証明

```lean
example : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 < y ∧ y < ε := by
  intro ε hε
  refine ⟨ε / 2, ?_, ?_⟩
  linarith
  linarith
```

</details>

## 第4問　有理数解がないことの二つの表し方

「二乗して 2 になる有理数は存在しない」と「どの有理数を二乗しても 2 にはならない」はどう言い換えられますか。今回は二つの文の真偽を決めず、同値だけを証明します。

```lean
example : (¬ ∃ x : ℚ, x ^ 2 = 2) ↔ (∀ x : ℚ, x ^ 2 ≠ 2) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
解が存在しないなら、どんな有理数 `x` でも `x ^ 2 = 2` とすると、その `x` が解になって矛盾します。逆にどの有理数も解でないなら、解の存在から候補を一つ取り出すだけで矛盾します。この言い換えに排中律は要りません。

### Lean での証明

```lean
example : (¬ ∃ x : ℚ, x ^ 2 = 2) ↔ (∀ x : ℚ, x ^ 2 ≠ 2) := by
  constructor
  intro h x hx
  exact h ⟨x, hx⟩
  intro h he
  rcases he with ⟨x, hx⟩
  exact h x hx
```

</details>

## 第5問　単射は共通部分を保つ

二つの像に共通の値があっても、それを生む入力は同じでしょうか。第15回の包含は使えます。等式を直接与える定理はこの問題では使わず、単射性が必要になる向きを確かめましょう。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
共通部分の像の元には `S` と `T` の両方に入る入力があるので、二つの像に入ります。逆に両方の像に入る `y` について、`s ∈ S`、`t ∈ T` で `f s = y = f t` となるものを取ります。単射性から `s = t` なので、`s` は共通部分に属し、`y` を与えます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  apply Set.Subset.antisymm
  exact TextII.imageInterSubset f S T
  intro y hy
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  have he : f s = f t := hsy.trans hty.symm
  have hst : s = t := hf he
  rw [← hst] at ht
  exact ⟨s, ⟨hs, ht⟩, hsy⟩
```

</details>

## 第6問　二つの一点集合から単射性を導く

第5問の等式がすべての `S, T` で成立するとします。`f a = f b` から `a = b` を引き出すには、どんな小さな集合にこの等式を使うとよいでしょうか。

```lean
example {α β : Type*} (f : α → β) (h : ∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) : Function.Injective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`f a = f b` なら、`f a` は `{a}` の像と `{b}` の像の両方に入ります。仮定により `{a} ∩ {b}` の像にも入るので、共通の元 `x` が存在します。`x = a` かつ `x = b` より `a = b` です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (h : ∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) : Function.Injective f := by
  intro a b hab
  have ha : f a ∈ f '' ({a} : Set α) := ⟨a, Set.mem_singleton_iff.mpr rfl, rfl⟩
  have hb : f a ∈ f '' ({b} : Set α) := ⟨b, Set.mem_singleton_iff.mpr rfl, hab.symm⟩
  have hy : f a ∈ f '' ({a} : Set α) ∩ f '' ({b} : Set α) := ⟨ha, hb⟩
  rw [← h ({a} : Set α) ({b} : Set α)] at hy
  rcases hy with ⟨x, hx, _⟩
  have hxa : x = a := Set.mem_singleton_iff.mp hx.1
  have hxb : x = b := Set.mem_singleton_iff.mp hx.2
  exact hxa.symm.trans hxb
```

</details>

## 第7問　共通部分の像で単射を特徴づける

第5問と第6問を組み合わせると、集合の像だけを使って単射をどう特徴づけられますか。両辺のどちらを仮定するかで、使う定理が変わります。

```lean
example {α β : Type*} (f : α → β) : (∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) ↔ Function.Injective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の二集合で共通部分の像が像の共通部分に等しければ、第6問の一点集合の議論により単射です。逆に単射なら、第5問によりすべての二集合で等式が成立します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : (∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) ↔ Function.Injective f := by
  constructor
  exact TextII.injOfImageInter f
  intro hf S T
  exact TextII.reviewImageInterOfInj f hf S T
```

</details>

## 第8問　逆像を写し直すと元の集合に含まれる

終域の部分集合 `T` の逆像を取り、もう一度 `f` で写します。もともと `T` にない値が紛れ込むことはあるでしょうか。第15回の包含を、今回は所属の定義から示しましょう。

```lean
example {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`y` が逆像の像に入るなら、`x ∈ f ⁻¹' T` かつ `f x = y` となる入力があります。逆像の定義より `f x ∈ T` ですから、`y ∈ T` です。写像に仮定は要りません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  intro y hy
  rcases hy with ⟨x, hx, hxy⟩
  change f x ∈ T at hx
  rw [hxy] at hx
  exact hx
```

</details>

## 第9問　全射なら逆像の像は元の集合に等しい

第8問の包含を逆向きにも示すには、`T` の各元に何があればよいでしょうか。結論を直接与える定理を使わず、全射性から入力を探しましょう。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
逆像の像は第8問より `T` に含まれます。逆に `y ∈ T` なら、全射性から `f x = y` となる `x` を選べます。`f x ∈ T` なので `x` は逆像に入り、`y` はその像に戻ります。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  apply Set.Subset.antisymm
  exact TextII.reviewImagePreimageSubset f T
  intro y hy
  rcases hf y with ⟨x, hxy⟩
  refine ⟨x, ?_, hxy⟩
  change f x ∈ T
  rw [hxy]
  exact hy
```

</details>

## 第10問　全体集合を使って全射性を導く

第9問の等式がどの `T` にも成り立つなら、`f` は全射でしょうか。終域のどの元にも一度に使える集合を考えましょう。

```lean
example {α β : Type*} (f : α → β) (h : ∀ T : Set β, f '' (f ⁻¹' T) = T) : Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の `y` は終域の全体集合に属します。`T = Set.univ` として仮定の等式を使えば、`y` は逆像の像に属します。したがって `f x = y` となる入力 `x` が存在し、`f` は全射です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (h : ∀ T : Set β, f '' (f ⁻¹' T) = T) : Function.Surjective f := by
  intro y
  have hy : y ∈ (Set.univ : Set β) := Set.mem_univ y
  rw [← h Set.univ] at hy
  rcases hy with ⟨x, _, hxy⟩
  exact ⟨x, hxy⟩
```

</details>

## 第11問　逆像の像で全射を特徴づける

第7問では二つの一点集合を選びました。逆像の像が元に戻るという等式から全射性を読み取るとき、決め手になった集合は何でしたか。

```lean
example {α β : Type*} (f : α → β) : (∀ T : Set β, f '' (f ⁻¹' T) = T) ↔ Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
すべての `T` で逆像の像が `T` に等しければ、第10問のように全体集合を代入して全射性が従います。逆に全射なら第9問の両方向の包含が成立します。第7問では入力を区別するために一点集合を、ここでは全出力を調べるために全体集合を使いました。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : (∀ T : Set β, f '' (f ⁻¹' T) = T) ↔ Function.Surjective f := by
  constructor
  exact TextII.surjOfImagePreimage f
  intro hf T
  exact TextII.reviewImagePreimageOfSurj f hf T
```

</details>

### 紙で考える課題

`f : {1, 2} → {a}` を考えます。`S = {1}`、`T = {2}` のとき、`f(S ∩ T)` と `f(S) ∩ f(T)` を計算してください。終域の任意の部分集合 `U` について `f(f⁻¹(U)) = U` は成り立ちますか。次に、単射でも全射でもない写像を一つ作り、第7問と第11問の等式がそれぞれ崩れる集合を挙げてください。

<details>
<summary>紙の課題の解答例を開く</summary>

**両方の入力が同じ出力を与える場合**

`f(1) = f(2) = a` です。入力の集合 `S = {1}` と `T = {2}` は交わりませんが、像はどちらも `{a}` です。

| 計算の順序 | 途中の集合 | 結果 |
| --- | --- | --- |
| 共通部分を取ってから写す | `S ∩ T = ∅` | `f(S ∩ T) = ∅` |
| 写してから共通部分を取る | `f(S) = f(T) = {a}` | `f(S) ∩ f(T) = {a}` |

第7問の等式が崩れるのは、同じ `a` を与える二つの入力が別々の集合に入っているためです。一方、終域は `{a}` で、`f` は全射です。`U = ∅` の逆像も像も空です。`U = {a}` の逆像は `{1, 2}` で、それを写すと `{a}` に戻ります。これで終域の部分集合をすべて調べました。

**終域を広げる場合**

`a ≠ b` として、`g : {1, 2} → {a, b}` を `g(1) = g(2) = a` とします。入力は重なり、`b` には届きません。`S, T` を変えなくても第7問の等式は上と同じ計算で崩れます。さらに `U = {b}` とすると、`g⁻¹(U) = ∅` なので `g(g⁻¹(U)) = ∅ ≠ {b}` です。これが第11問の等式への反例です。

</details>

## 第12問　同値類の等号と同値関係

同値関係 `r` で二つの類が一致するとき、代表元どうしについて何が言えますか。逆向きには、片方の類に入る元をもう片方へ移すために、同値関係の性質を選びましょう。

```lean
example {α : Type*} (r : α → α → Prop) (hr : Equivalence r) (a b : α) : TextII.eqClass r a = TextII.eqClass r b ↔ r a b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
反射性により `a` は自分の類に入ります。二つの類が等しければ `a` は `b` の類にも入るので `r a b` です。逆に `r a b` なら、推移性により `r x a` から `r x b` が従います。対称性で `r b a` を得れば逆向きも従うので、二つの類は等しくなります。

### Lean での証明

```lean
example {α : Type*} (r : α → α → Prop) (hr : Equivalence r) (a b : α) : TextII.eqClass r a = TextII.eqClass r b ↔ r a b := by
  constructor
  intro h
  have ha : a ∈ TextII.eqClass r a := hr.refl a
  rw [h] at ha
  exact ha
  intro hab
  ext x
  constructor
  intro hxa
  exact hr.trans hxa hab
  intro hxb
  exact hr.trans hxb (hr.symm hab)
```

</details>

## 第13問　ビットに割り当てる番号の正値性

正の自然数 `n` に対し、`false` に `2n − 1`、`true` に `2n` を割り当てます。どちらの番号も正になるでしょうか。Lean の `ℕ` には `0` も含まれるので、ここでは `0 < n` を仮定します。

```lean
example (n : ℕ) (hn : 0 < n) (b : Bool) : 0 < TextII.parityValue n b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`n ≥ 1` なので `2n ≥ 2` です。したがって `2n − 1 ≥ 1` であり、`2n` も正です。`n = 0` を許すと、自然数の引き算では両方の番号が 0 になってしまいます。

### Lean での証明

```lean
example (n : ℕ) (hn : 0 < n) (b : Bool) : 0 < TextII.parityValue n b := by
  cases b
  change 0 < 2 * n - 1
  omega
  change 0 < 2 * n
  omega
```

</details>

## 第14問　奇数と偶数への振り分け

第13問で番号が正だと分かったので、番号とその証明を組にして `TextII.PosNat` の元を作れます。`TextII.parityMap` の出力から `.val` を取り出すと、ビットごとにどの式が現れますか。

画面の `↑n` は正の自然数 `n` から取り出した値 `n.val` です。`↑(TextII.parityMap (n, false))` も、下の式では `(TextII.parityMap (n, false)).val` と書いています。

```lean
example (n : TextII.PosNat) : (TextII.parityMap (n, false)).val = 2 * n.val - 1 ∧ (TextII.parityMap (n, true)).val = 2 * n.val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`(n, false)` の番号は `2 * n.val - 1`、`(n, true)` の番号は `2 * n.val` です。`.val` で数の部分を見ると、第13問で扱った計算規則がそのまま現れます。

### Lean での証明

```lean
example (n : TextII.PosNat) : (TextII.parityMap (n, false)).val = 2 * n.val - 1 ∧ (TextII.parityMap (n, true)).val = 2 * n.val := by
  constructor
  rfl
  rfl
```

</details>

## 第15問　番号から元の自然数とビットが決まる

同じ番号を受け取ったとき、ビットと元の正の自然数は両方とも復元できますか。番号の偶奇が合う場合と合わない場合を分けてみましょう。

```lean
example (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (b c : Bool) (h : TextII.parityValue n b = TextII.parityValue m c) : n = m ∧ b = c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`n, m` が正なので、`false` の番号は奇数、`true` の番号は偶数です。番号が同じならビットは一致します。奇数どうしなら両辺に 1 を足し、偶数どうしならそのまま、二倍した数の等式から `n = m` を得ます。

### Lean での証明

```lean
example (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (b c : Bool) (h : TextII.parityValue n b = TextII.parityValue m c) : n = m ∧ b = c := by
  cases b <;> cases c
  change 2 * n - 1 = 2 * m - 1 at h
  exact ⟨by omega, rfl⟩
  change 2 * n - 1 = 2 * m at h
  omega
  change 2 * n = 2 * m - 1 at h
  omega
  change 2 * n = 2 * m at h
  exact ⟨by omega, rfl⟩
```

</details>

## 第16問　奇数と偶数への振り分けは単射

第15問の結論は自然数とビットの等号でした。これを `TextII.PosNat × Bool` の組の等号に戻すには、どの段階で部分型の外延性を使えばよいでしょうか。

```lean
example : Function.Injective TextII.parityMap := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
出力の等号から自然数としての値が等しいと分かります。第15問により入力の自然数とビットがそれぞれ一致します。正の自然数の部分型は値が等しければ等しいので、二つの入力の組は一致します。

### Lean での証明

```lean
example : Function.Injective TextII.parityMap := by
  intro p q h
  have hv := congrArg Subtype.val h
  have he := TextII.parityValueInj p.1.val q.1.val p.1.property q.1.property p.2 q.2 hv
  exact Prod.ext (Subtype.ext he.1) he.2
```

</details>

## 第17問　偶数の原像を構成する

番号から入力を復元してみましょう。正の偶数 `y` が届いたとき、第14問のどちらの式を逆に解けばよいでしょうか。

```lean
example (y : TextII.PosNat) (h : y.val % 2 = 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の偶数 `y` は少なくとも 2 なので、`y / 2` は正です。これに `true` を添えると、番号は `2 * (y / 2) = y` になります。余りが 0 という仮定は、割り算で値を失わないことを保証します。

### Lean での証明

```lean
example (y : TextII.PosNat) (h : y.val % 2 = 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  have hy := y.property
  have hp : 0 < y.val / 2 := by omega
  refine ⟨(⟨y.val / 2, hp⟩, true), ?_⟩
  apply Subtype.ext
  change 2 * (y.val / 2) = y.val
  omega
```

</details>

## 第18問　奇数の原像を構成する

第17問と違い、今度の番号は奇数です。`2n − 1` の計算をどの順に戻せば、最小の奇数にも使える方法になるでしょうか。

```lean
example (y : TextII.PosNat) (h : y.val % 2 ≠ 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
奇数 `y` に 1 を足すと正の偶数になります。`(y + 1) / 2` と `false` を組にすれば、二倍してから 1 を引いて `y` に戻ります。`y = 1` の場合も第1成分は正です。

### Lean での証明

```lean
example (y : TextII.PosNat) (h : y.val % 2 ≠ 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  have hy := y.property
  have hp : 0 < (y.val + 1) / 2 := by omega
  refine ⟨(⟨(y.val + 1) / 2, hp⟩, false), ?_⟩
  apply Subtype.ext
  change 2 * ((y.val + 1) / 2) - 1 = y.val
  omega
```

</details>

## 第19問　偶奇で原像を選んで全射性を示す

どんな正の番号を指定されても、第17問と第18問のどちらかで原像を作れますか。二つの補題の仮定を見比べましょう。

```lean
example : Function.Surjective TextII.parityMap := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の正の番号について、偶数なら第17問、奇数なら第18問から原像が得られます。これで全射性が従います。ここでの `by_cases` は自然数の余りと 0 の等号を判定できるため、一般の命題に対する排中律を必要としません。

### Lean での証明

```lean
example : Function.Surjective TextII.parityMap := by
  intro y
  by_cases h : y.val % 2 = 0
  exact TextII.parityEvenPreimage y h
  exact TextII.parityOddPreimage y h
```

</details>

## 第20問　正の自然数とビットの組を正の自然数に対応させる

番号が漏れず、しかも同じ番号が別の組に割り当てられないことを、どの二問で確認しましたか。それぞれを全単射の条件と照らし合わせましょう。

```lean
example : Function.Bijective TextII.parityMap := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第16問により同じ番号を持つ二つの入力は一致し、第19問によりどの正の番号にも入力があります。したがって各番号の原像はちょうど一つで、`TextII.parityMap` は全単射です。

### Lean での証明

```lean
example : Function.Bijective TextII.parityMap := by
  exact ⟨TextII.parityInj, TextII.paritySurj⟩
```

</details>

### 紙で考える課題

`n = 1, 2, 3, 4` について、`TextII.parityMap` の二つの出力を表にしてください。第18回第47問の `TextII.intCode` は、非負の整数 `z` に `2z + 1`、負の整数 `z` に `−2z` を割り当てます。各出力に対応する整数を表に書き足し、整数をどう二組に分けたのか説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

**同じ番号が付く入力を横に並べます。**

| `n` | `(n, false)` の番号 | 対応する整数 | `(n, true)` の番号 | 対応する整数 |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 0 | 2 | −1 |
| 2 | 3 | 1 | 4 | −2 |
| 3 | 5 | 2 | 6 | −3 |
| 4 | 7 | 3 | 8 | −4 |

第18回第47問の `TextII.intCode` で、正の自然数 `n` から作った二つの整数の番号を計算します。

- `n − 1` は非負ですから、番号は $2(n-1)+1=2n-1$ です。これは `(n, false)` の番号です。
- `−n` は負ですから、番号は $-2(-n)=2n$ です。これは `(n, true)` の番号です。

整数全体を、非負の列 `0, 1, 2, …` と負の列 `−1, −2, −3, …` に分けました。`n` がそれぞれの列で何番目かを表し、ビットがどちらの列を読むかを表します。逆に `z ≥ 0` なら `(z + 1, false)`、`z < 0` なら `(−z, true)` に戻せます。これでどの整数も重複なく取り出せます。

</details>

## 第21問　長さを固定したビット列は有限

ビットを一つから `n` 個に増やしましょう。各位置を `Fin n` で表すとき、`Fin n → Bool` という型の元はいくつありますか。長さが 0 の場合も考えてください。

```lean
example (n : ℕ) : Finite (Fin n → Bool) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各位置で二通りの値を選べるので、長さ `n` の列は `2 ^ n` 個です。長さ 0 でも空列が一つあり、`2 ^ 0 = 1` と一致します。`infer_instance` が関数の型の有限性を導くとき、`Fin n` と `Bool` の有限性はそれぞれ何を保証していたか、位置と値に分けて説明してみましょう。

### Lean での証明

```lean
example (n : ℕ) : Finite (Fin n → Bool) := by
  infer_instance
```

[補足教材での確認](../Test/World28Supplement.lean)　`#synth Finite (Fin n → Bool)` は `Pi.finite` を返します。ここで有限なのは、位置を集めた型 `Fin n` と、それぞれの位置に書ける値の型 `Bool` です。位置を `ℕ` 全体に替えると、この推論に必要な条件が一つ失われます。

</details>

## 第22問　長さとビット列の組は可算

長さに上限を置かなくても、有限ビット列をすべて数え上げられるでしょうか。`TextII.BinaryWords` の元 `⟨n, w⟩` は、長さ `n` とその長さの列 `w` の組です。

```lean
example : Countable TextII.BinaryWords := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
長さは自然数で数えられます。各長さについて、第21問の有限な列全体は可算です。したがって長さ別の列を区別して集めた全体も可算です。`infer_instance` が使える二つの事実を、添字の可算性と各長さでの可算性に分けてみましょう。次からは列そのものに番号を付けます。

### Lean での証明

```lean
example : Countable TextII.BinaryWords := by
  infer_instance
```

[補足教材での確認](../Test/World28Supplement.lean)　`#synth Countable TextII.BinaryWords` は `instCountableSigma` を返します。第一成分の長さは可算個、各長さの第二成分も可算個です。後者には、位置が有限で各位置の選択肢が可算なら関数全体も可算になるという `instCountableForallOfFinite` を使えます。第21問の定理名を直接呼び出す必要はありません。

</details>

## 第23問　有限列の符号化を計算する

列を `List Bool` で表し、空列の符号を 0 とします。先頭が `false` なら残りの符号の二倍に 1 を、`true` なら二倍に 2 を足します。`[false, true]` の符号を求めるとき、どちらのビットから計算しますか。

```lean
example : TextII.binaryCode [false, true] = 5 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
まず `[]` の符号は 0 で、`[true]` の符号は `2 * 0 + 2 = 2` です。その先頭に `false` を加えると `2 * 2 + 1 = 5` になります。最後に処理した先頭のビットが、符号の偶奇を決めます。

### Lean での証明

```lean
example : TextII.binaryCode [false, true] = 5 := by
  rfl
```

</details>

## 第24問　空でない列の符号は正

空列に割り当てた 0 を、先頭のある列にも割り当ててしまうことはあるでしょうか。先頭を付けるときに足す数に注目しましょう。

```lean
example (b : Bool) (l : List Bool) : 0 < TextII.binaryCode (b :: l) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
残りの符号を `k` とすると、新しい符号は `2k + 1` または `2k + 2` です。`k ≥ 0` なのでいずれも正です。これで空列と先頭のある列を符号で区別できます。

### Lean での証明

```lean
example (b : Bool) (l : List Bool) : 0 < TextII.binaryCode (b :: l) := by
  cases b
  change 0 < 2 * TextII.binaryCode l + 1
  omega
  change 0 < 2 * TextII.binaryCode l + 2
  omega
```

</details>

## 第25問　同じ符号なら先頭と残りの符号が一致

第15問では番号の偶奇からビットが決まりました。二つの空でない列の符号が等しいとき、先頭に加えて、残りの列についてどこまで言えるでしょうか。

```lean
example (b c : Bool) (l r : List Bool) (h : TextII.binaryCode (b :: l) = TextII.binaryCode (c :: r)) : b = c ∧ TextII.binaryCode l = TextII.binaryCode r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
符号の偶奇が同じなら先頭は一致します。両辺から同じ加数を除いて二倍を消すと、残りの符号も一致します。ここで得たのは残りの**符号**の等号です。残りの**列**の等号へ進むところが帰納法の出番です。

### Lean での証明

```lean
example (b c : Bool) (l r : List Bool) (h : TextII.binaryCode (b :: l) = TextII.binaryCode (c :: r)) : b = c ∧ TextII.binaryCode l = TextII.binaryCode r := by
  cases b <;> cases c
  simp [TextII.binaryCode] at h
  exact ⟨rfl, by omega⟩
  simp [TextII.binaryCode] at h
  omega
  simp [TextII.binaryCode] at h
  omega
  simp [TextII.binaryCode] at h
  exact ⟨rfl, by omega⟩
```

</details>

## 第26問　有限列の符号化：帰納法の基底段階

左の列について帰納法を行います。左が空列のとき、符号が等しい右の列 `r` には何が残るでしょうか。帰納法で示す性質に `∀ r` を含めておきます。

```lean
example : ∀ r : List Bool, TextII.binaryCode [] = TextII.binaryCode r → ([] : List Bool) = r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
比較相手が空列なら結論は明らかです。先頭があるなら、第24問によりその符号は正で、空列の符号 0 とは一致しません。これで任意の `r` に対する基底段階を示しました。

### Lean での証明

```lean
example : ∀ r : List Bool, TextII.binaryCode [] = TextII.binaryCode r → ([] : List Bool) = r := by
  intro r h
  rcases r with _ | ⟨b, r⟩
  rfl
  have hp := TextII.binaryCodeConsPos b r
  change 0 = TextII.binaryCode (b :: r) at h
  omega
```

</details>

## 第27問　有限列の符号化：帰納段階

左の列が `b :: l` のとき、右の列からも先頭を外すと、比較相手が変わります。第26問で `∀ r` を性質に含めたことが、どの時点で役に立つでしょうか。

```lean
example (b : Bool) (l : List Bool) (ih : ∀ r : List Bool, TextII.binaryCode l = TextII.binaryCode r → l = r) : ∀ r : List Bool, TextII.binaryCode (b :: l) = TextII.binaryCode r → b :: l = r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
右が空なら符号の正値性に反します。右が `c :: r` なら、第25問により `b = c` で、`l` と `r` の符号も一致します。帰納法の仮定は任意の比較相手に使えるので、`c :: r` から先頭を外した `r` にも適用でき、`l = r` が得られます。

### Lean での証明

```lean
example (b : Bool) (l : List Bool) (ih : ∀ r : List Bool, TextII.binaryCode l = TextII.binaryCode r → l = r) : ∀ r : List Bool, TextII.binaryCode (b :: l) = TextII.binaryCode r → b :: l = r := by
  intro r h
  rcases r with _ | ⟨c, r⟩
  have hp := TextII.binaryCodeConsPos b l
  change TextII.binaryCode (b :: l) = 0 at h
  omega
  rcases TextII.binaryCodeConsEq b c l r h with ⟨hbc, ht⟩
  have hl := ih r ht
  rw [hbc, hl]
```

</details>

## 第28問　有限列の符号化は単射

第26・27問の二つの結果を、列についての帰納法にどう渡せば単射性が得られるでしょうか。`Function.Injective` の中に隠れている二つの列を見てみましょう。

```lean
example : Function.Injective TextII.binaryCode := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
左の列 `l` について「任意の列 `r` と符号が一致すれば `l = r`」を示します。空列では第26問がこの性質を与えます。`l` がこの性質を満たせば、第27問により `b :: l` も満たします。帰納法によってどの列でも成立するので、符号化は単射です。

### Lean での証明

```lean
example : Function.Injective TextII.binaryCode := by
  unfold Function.Injective
  apply TextII.listInduction
  exact TextII.binaryCodeNil
  exact TextII.binaryCodeStep
```

</details>

## 第29問　符号化を使って有限ビット列を数える

第22問では長さで列を分類しました。第28問の符号化を使えば、長さを別に記録せずに可算性を示せるでしょうか。Lean では単射性から可算性までを示し、全射性は紙の課題で調べます。

```lean
example : Countable (List Bool) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`TextII.binaryCode` は有限ビット列から自然数への単射です。したがって有限ビット列全体は可算です。ここまでの結論には、すべての自然数が符号として現れることを示す必要はありません。

### Lean での証明

```lean
example : Countable (List Bool) := by
  exact TextII.binaryCodeInj.countable
```

</details>

### 紙で考える課題

`TextII.binaryCode` の符号が `0` から `6` までの列を、符号から逆算して表にしてください。正の符号の偶奇から先頭と残りの符号を求めると、どの自然数から始めても空列にたどり着くのはなぜでしょうか。この方法で全射性を示し、第28問の結果と合わせてください。

<details>
<summary>紙の課題の解答例を開く</summary>

**符号から先頭を読む**

`0` のときは空列です。正の符号 `m` のときは先頭を一つ読み、残りの符号 `k` に同じ手順を使います。

| 符号 `m` | 先頭 | 残りの符号 `k` | 列 |
| ---: | --- | ---: | --- |
| 0 | なし | — | `[]` |
| 1 | `false` | 0 | `[false]` |
| 2 | `true` | 0 | `[true]` |
| 3 | `false` | 1 | `[false, false]` |
| 4 | `true` | 1 | `[true, false]` |
| 5 | `false` | 2 | `[false, true]` |
| 6 | `true` | 2 | `[true, true]` |

![空列の符号0を根とする木。左の枝で先頭にfalseを付け、右の枝でtrueを付けます。5から2、0と上に戻るとfalse、trueの順に読めます。](world28-binary-code.svg)

図を下にたどるときは先頭にビットを**付けます**。逆に上にたどるときは先頭から**読み取ります**。例えば `5 = 2 × 2 + 1` から最初に `false`、続いて `2 = 2 × 0 + 2` から `true` を読みます。残りの符号が 0 になったので、`[false, true]` で終わります。第23問の計算を逆にたどれました。

**必ず停止して元の符号を返す理由**

任意の自然数 $m$ がある列の符号であることを強い帰納法で示します。$m=0$ なら `[]` が使えます。$m>0$ とし、$m$ 未満のすべての符号には対応する列があると仮定します。

- 奇数なら $k=(m-1)/2$ とします。$0\le k<m$ なので符号 $k$ の列 `l` があり、`false :: l` の符号は $2k+1=m$ です。
- 正の偶数なら $m\ge2$ なので $k=(m-2)/2$ は自然数で、$k<m$ です。符号 $k$ の列 `l` を取ると、`true :: l` の符号は $2k+2=m$ です。

残りの符号は毎回小さくなるため、有限回で 0 に着きます。上の二式は、読み取った列を符号化すると元の数に戻ることも保証します。したがって `TextII.binaryCode` は全射です。第28問の単射性を合わせると、有限ビット列全体と自然数全体の全単射が得られます。

</details>

## 第30問　有限列全体と無限列全体の違い

どれほど長い列も許すことと、終わりのない列を許すことには、どんな違いがあるでしょうか。`List Bool` と `TextII.BitSeq` の大きさを比べます。

```lean
example : Countable (List Bool) ∧ ¬ Countable TextII.BitSeq := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各列に終わりがあれば、長さに共通の上限がなくても自然数で番号を付けられます。一方、`TextII.BitSeq` は `ℕ → Bool` です。無限列の列挙を与えても、対角成分を反転した列が漏れるため、こちらは非可算です。

### Lean での証明

```lean
example : Countable (List Bool) ∧ ¬ Countable TextII.BitSeq := by
  constructor
  exact TextII.binaryListsCountable
  exact TextII.bitSeqNotCountable
```

</details>

## 第31問　冪集合への全射がなければ全単射もない

第21回で、どんな型からもその冪集合への全射は作れないと分かりました。`α ≃ Set α` の元が一つあると、どこで矛盾するでしょうか。全単射の不存在を直接述べる定理は使わず、全射の不存在を使いましょう。

```lean
example (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`α` と `Set α` の間に全単射があれば、それは特に `α` から `Set α` への全射です。しかし、どの写像にもその像から漏れる対角集合があるので、全射は存在しません。したがって全単射も存在しません。

### Lean での証明

```lean
example (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoSurj e e.surjective
```

</details>

## 第32問　Russell の逆理を二つの場合に分ける

第31問の対角集合では「自分の行に自分が入るか」を調べました。`E x R` を「`x` は `R` に属する」と読むと、`R` 自身を代入したとき、どんな同値が現れるでしょうか。第22回の不存在定理を使わず、今回は `by_cases` で両方の枝をたどります。

```lean
example {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, ∀ x : U, E x R ↔ ¬ E x x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
条件を `R` 自身に適用すると `E R R ↔ ¬ E R R` です。自己所属すると仮定すると、順方向から自己所属が否定されます。自己所属しないと仮定すると、逆方向から自己所属が従います。両方の枝で矛盾します。

ここでの `by_cases` は任意の命題に対する排中律を使います。第22回第27問の方法なら、順方向でまず非所属を証明してから逆方向を使えるので、排中律は要りません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, ∀ x : U, E x R ↔ ¬ E x x := by
  intro h
  rcases h with ⟨R, hR⟩
  have hself : E R R ↔ ¬ E R R := hR R
  by_cases hmem : E R R
  have hn : ¬ E R R := hself.mp hmem
  exact hn hmem
  apply hmem
  exact hself.mpr hmem
```

[補足教材の別証明](../Test/World28Supplement.lean)　`TextII.World28.withoutCases` では、自己所属を仮定したときの矛盾からまず `¬ E R R` を作ります。この否定を同値の逆方向に渡せば `E R R` が得られ、矛盾します。`#print axioms` でこの証明と `TextII.russellImpossible` の依存先を比較できます。

</details>

## 第33問　商型上の整数の加法

第26回で作った整数に戻りましょう。`(1, 4)` と `(5, 2)` の表す整数を足したとき、得られる組が `(0, 0)` と違っても、同じ整数になるのはなぜでしょうか。

```lean
example : TextII.intAdd (TextII.mkInt (1, 4)) (TextII.mkInt (5, 2)) = TextII.mkInt (0, 0) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
成分ごとに足して `(6, 6)` を得ます。`(0, 0)` と比べると交差和はともに `6 + 0` です。したがって二つの組は同値で、求める和は零の類です。

### Lean での証明

```lean
example : TextII.intAdd (TextII.mkInt (1, 4)) (TextII.mkInt (5, 2)) = TextII.mkInt (0, 0) := by
  change TextII.mkInt (6, 6) = TextII.mkInt (0, 0)
  apply Quotient.sound
  change 6 + 0 = 6 + 0
  norm_num
```

</details>

## 第34問　商型上の整数の乗法

第33問と同じ商型で積を計算します。`(2 − 3)(4 − 1)` を展開すると、正の項と負の項をそれぞれどの成分に集めることになりますか。

```lean
example : TextII.intMul (TextII.mkInt (2, 3)) (TextII.mkInt (4, 1)) = TextII.mkInt (0, 3) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
正の側は `2 × 4 + 3 × 1 = 11`、負の側は `2 × 1 + 3 × 4 = 14` です。組 `(11, 14)` と `(0, 3)` は `11 + 3 = 14 + 0` を満たすので、積は `−3` を表す類です。

### Lean での証明

```lean
example : TextII.intMul (TextII.mkInt (2, 3)) (TextII.mkInt (4, 1)) = TextII.mkInt (0, 3) := by
  change TextII.mkInt (11, 14) = TextII.mkInt (0, 3)
  apply Quotient.sound
  change 11 + 3 = 14 + 0
  norm_num
```

</details>

## 第35問　符号の反転は自身が逆写像

ここからは Lean の整数 `ℤ` を使います。符号を反転する写像の逆写像として、同じ写像をもう一度使えるでしょうか。

```lean
example (n : ℤ) : -(-n) = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の整数 `n` に対して `−(−n) = n` です。したがって、符号反転を二度続けた写像は恒等写像で、符号反転自身が逆写像になります。

### Lean での証明

```lean
example (n : ℤ) : -(-n) = n := by
  ring
```

</details>

## 第36問　符号反転は全単射

第35問で確かめた逆写像を備えた `TextII.negEquiv : ℤ ≃ ℤ` から、単射性と全射性をどう取り出せますか。

ゴールにある `⇑TextII.negEquiv` は、全単射に含まれる写像を関数 `ℤ → ℤ` として使うことを表します。Lean がこの変換を補うので、入力するときは `TextII.negEquiv` と書けます。第37・39問でも同じ記号が現れます。

```lean
example : Function.Bijective TextII.negEquiv := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`−m = −n` なら両辺の符号を反転して `m = n` を得るので単射です。また、どんな整数 `y` に対しても `−y` がその原像になるので全射です。よって符号反転は全単射です。

### Lean での証明

```lean
example : Function.Bijective TextII.negEquiv := by
  constructor
  exact TextII.negEquiv.injective
  exact TextII.negEquiv.surjective
```

</details>

## 第37問　符号反転は加法を保つ

第36問の全単射について、和の符号を反転する操作と、それぞれの符号を反転して足す操作は一致するでしょうか。

```lean
example : TextII.PreservesAdd TextII.negEquiv := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の整数 `m, n` について、和の符号を反転すると `−(m + n) = (−m) + (−n)` です。これは各整数の符号を反転してから加えた値と一致するので、加法を保ちます。

### Lean での証明

```lean
example : TextII.PreservesAdd TextII.negEquiv := by
  intro m n
  change -(m + n) = -m + -n
  ring
```

</details>

## 第38問　符号反転による加法同型

第37問の性質を全単射に付け加えたのが `TextII.negAddEquiv : ℤ ≃+ ℤ` です。`≃+` に含まれているどの事実を使えば、毎回計算し直さずに済むでしょうか。

```lean
example (m n : ℤ) : TextII.negAddEquiv (m + n) = TextII.negAddEquiv m + TextII.negAddEquiv n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
符号反転は全単射で、和を和に移します。この二つを備えた加法同型には、和の像が像の和に等しいという性質が含まれます。`map_add` はその性質を指定した二元に適用します。

### Lean での証明

```lean
example (m n : ℤ) : TextII.negAddEquiv (m + n) = TextII.negAddEquiv m + TextII.negAddEquiv n := by
  exact TextII.negAddEquiv.map_add m n
```

</details>

## 第39問　符号反転は通常の順序を保たない

第27回第8問の紙の課題で比べた写像の一つが、`TextII.negEquiv` です。第37問で加法を保ったこの写像は、整数の大小関係も保つでしょうか。

画面の `¬Monotone ⇑TextII.negEquiv` は、下の命題と同じ意味です。第36問と同じく `⇑` は全単射を関数として読むための記号です。

```lean
example : ¬ Monotone TextII.negEquiv := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
例えば `0 ≤ 1` です。符号反転が単調なら `−0 ≤ −1` となりますが、`0 > −1` なので矛盾します。符号反転は加法を保つ全単射でも、通常の順序を保ちません。どの構造に注目するかで、同じ写像についての答えが変わります。

### Lean での証明

```lean
example : ¬ Monotone TextII.negEquiv := by
  intro h
  have h01 : (0 : ℤ) ≤ 1 := by norm_num
  have he := h h01
  change -(0 : ℤ) ≤ -1 at he
  norm_num at he
```

### 第28回のまとめ

#### 一点集合と全体集合の使い分け

すべての `S, T` で `f '' (S ∩ T) = f '' S ∩ f '' T` が成り立つことは単射性と同値です。二つの入力だけを調べるには、それぞれの一点集合を使いました。すべての `T` で `f '' (f ⁻¹' T) = T` が成り立つことは全射性と同値です。こちらは終域の全体集合を選ぶと、すべての出力に一度に手が届きます。

#### 番号から入力を読み取る

正の自然数とビットの組には、奇数と偶数を振り分けて全単射を作りました。有限列では空列に 0 を残し、正の符号の偶奇で先頭を区別しました。列の単射性を帰納法で示すときは、比較相手を任意にしておくと、先頭を外した後の短い列どうしにも帰納法の仮定を使えます。

#### 長さの上限と列の終わり

長さに上限がなくても、各列に終わりがあれば有限ビット列全体は可算です。一方、無限ビット列全体は対角線論法で非可算と分かります。第31問でも、全射から漏れる対角集合を使って冪集合への全単射を排除しました。

#### 場合分けと排中律

第19問は自然数の余りを計算して判定できます。第32問の `by_cases` では、一般の所属関係について自己所属が成り立つかを分けるために排中律を使いました。第22回第27問では同じ矛盾を同値の二方向だけから導きました。排中律を使ったのは今回選んだ証明です。

#### 同じ写像で何を保てるか

整数を表す組は交差和で比べ、代表元が違っても同じ整数になりうることを確認しました。整数の符号反転は加法を保つ全単射ですが、大小は逆転します。次は[第29回「発展演習」](world29.md)で、商集合を通る写像や、二本の二値列を一本にまとめる方法に取り組めます。

</details>
