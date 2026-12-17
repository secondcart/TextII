# 第28回　基本演習

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全39問。集合・写像・可算性・数の構成・同型の証明方法を選び直すことが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World28Supplement.lean)

## 第1問　集合演算と要素追跡

要素追跡で証明しましょう。集合の等号と連言の組み立て方を思い出してください。まず自分で最初の一手を考えてみましょう。

```lean
example {α : Type*} (A B C : Set α) : A ∩ (B \ C) = (A ∩ B) \ C := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
左辺に入るための条件は、A に属し、さらに B に属して C に属さないことである。右辺では A と B の両方に属し、C に属さないことを求める。連言の括り方を変えただけなので二つの集合は等しい。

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

対象を先に固定するのか、条件を満たす対象を自分で選ぶのかを確認します。量化の順序が変わると、どの変数を選び方に使えるかも変わります。

記述式の翻訳は ∀ x : ℝ, ∃ y : ℝ, x < y です。証明は補充演習です。

```lean
example : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
実数 x を任意に取る。y = x+1 と置くと、1 が正であることから y は x より大きい。この選び方はどの実数にも使えるので実数に最大元はない。

### Lean での証明

```lean
example : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  use x + 1
  linarith
```

</details>

## 第3問　より小さい正の実数の存在

対象を先に固定するのか、条件を満たす対象を自分で選ぶのかを確認します。量化の順序が変わると、どの変数を選び方に使えるかも変わります。

存在する実数が正であるという条件も必要です。量化記号への翻訳を確認した後、証明に進みます。

```lean
example : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 < y ∧ y < ε := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
正の実数 ε が与えられたら y = ε/2 と取る。正の数を 2 で割っても正であり、ε−y も ε/2 で正である。したがって 0 < y < ε の二条件が成り立つ。

### Lean での証明

```lean
example : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 < y ∧ y < ε := by
  intro ε hε
  refine ⟨ε / 2, ?_, ?_⟩
  linarith
  linarith
```

</details>

## 第4問　有理数解の不存在の二つの表現

対象を先に固定するのか、条件を満たす対象を自分で選ぶのかを確認します。量化の順序が変わると、どの変数を選び方に使えるかも変わります。

ここで証明するのは二つの翻訳の論理的同値性であり、平方根2の無理性そのものではありません。

```lean
example : (¬ ∃ x : ℚ, x ^ 2 = 2) ↔ (∀ x : ℚ, x ^ 2 ≠ 2) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
有理数解が存在しなければ、任意に選んだ有理数の平方が 2 に等しいことはない。逆にどの有理数も条件を満たさなければ、解の存在を仮定してその解を代入すると矛盾する。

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

## 第5問　単射なら像の共通部分の等式が成立

集合への作用から写像の性質を読み取ります。「すべての集合について」と言われたとき、特に一点集合に適用すると、元についての情報を取り出せます。

第15ワールドの要素追跡を復習します。一方向の包含は単射性なしで成立します。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
共通部分の元の像は両方の像に入る。逆に両方の像に入る元を取ると、S と T のそれぞれに原像がある。単射性でその二つは一致するので、共通部分に原像がある。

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

## 第6問　像の等式から単射性

集合への作用から写像の性質を読み取ります。「すべての集合について」と言われたとき、特に一点集合に適用すると、元についての情報を取り出せます。

全称命題にどの集合を代入すると元の等号が得られるでしょうか。ここがこの問題の核心です。

```lean
example {α β : Type*} (f : α → β) (h : ∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) : Function.Injective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
f(a) = f(b) とする。一点集合 {a}, {b} の像は共通の値を含む。仮定の等式により、その値には二つの一点集合の共通部分に原像がある。この原像は a にも b にも等しいから a = b である。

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

## 第7問　像の共通部分と単射性の必要十分条件

集合への作用から写像の性質を読み取ります。「すべての集合について」と言われたとき、特に一点集合に適用すると、元についての情報を取り出せます。

二方向で何を仮定し何を示すのかを確認します。

```lean
example {α β : Type*} (f : α → β) : (∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) ↔ Function.Injective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
すべての集合で等式が成り立つなら、二つの一点集合に適用して単射性を得る。逆に単射なら、両方の像から得た同じ値の原像は一致し、共通部分の像に入る。反対の包含は常に成り立つ。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : (∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) ↔ Function.Injective f := by
  constructor
  exact TextII.injOfImageInter f
  intro hf S T
  exact TextII.reviewImageInterOfInj f hf S T
```

</details>

## 第8問　像と逆像の包含

集合への作用から写像の性質を読み取ります。「すべての集合について」と言われたとき、特に一点集合に適用すると、元についての情報を取り出せます。

単射性も全射性も不要です。逆像と逆写像を混同しないでください。

```lean
example {α β : Type*} (f : α → β) (T : Set β) : f '' (f ⁻¹' T) ⊆ T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
左辺の元 y には、逆像に属する原像 x があり、f(x) = y である。逆像の定義から f(x) は T に属する。この等式を使って y も T に入ると分かる。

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

## 第9問　全射なら等式が成立

集合への作用から写像の性質を読み取ります。「すべての集合について」と言われたとき、特に一点集合に適用すると、元についての情報を取り出せます。

全射性は逆方向の包含に必要です。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Surjective f) (T : Set β) : f '' (f ⁻¹' T) = T := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
逆像を再び写した集合は常に T に含まれる。逆に T の元 y を一つ取ると、全射性より f(x) = y となる x がある。この x は T の逆像に属するから、y はその像に含まれる。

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

## 第10問　像と逆像の等式から全射性

第6問では一点集合を使いました。ここでは T に終域全体を選びましょう。任意の y が必ずその集合に入ることを使えます。

```lean
example {α β : Type*} (f : α → β) (h : ∀ T : Set β, f '' (f ⁻¹' T) = T) : Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
終域の任意の元 y を取る。終域全体の逆像を写すと、仮定より終域全体に一致する。したがって y はその像に属し、像の定義から f(x) = y を満たす x を得る。よって f は全射である。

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

## 第11問　像と逆像の等式と全射性の必要十分条件

集合への作用から写像の性質を読み取ります。「すべての集合について」と言われたとき、特に一点集合に適用すると、元についての情報を取り出せます。

必要十分条件をまとめます。

```lean
example {α β : Type*} (f : α → β) : (∀ T : Set β, f '' (f ⁻¹' T) = T) ↔ Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
等式が常に成り立つなら、終域全体に適用してどの元の原像も取れる。逆に全射なら T の各元は逆像の元の像として表せる。像に余分な元は入らないので等式が成立する。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : (∀ T : Set β, f '' (f ⁻¹' T) = T) ↔ Function.Surjective f := by
  constructor
  exact TextII.surjOfImagePreimage f
  intro hf T
  exact TextII.reviewImagePreimageOfSurj f hf T
```

</details>

## 第12問　同値類の等号と同値関係

第11ワールドの `eqClass` を再利用します。商型の等号ではなく、集合としての同値類の等号です。

```lean
example {α : Type*} (r : α → α → Prop) (hr : Equivalence r) (a b : α) : TextII.eqClass r a = TextII.eqClass r b ↔ r a b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
同値類が等しければ、一方の代表元は反射性から自分の類に入り、したがって他方の類にも入る。逆に代表元が同値なら、対称性と推移性によって一方の類の元は他方にも入る。よって二つの類は等しい。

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

## 第13問　番号が正である

正の自然数 n とビットの組に、2n−1 か 2n という連続した二つの番号を割り当てます。出力の偶奇を見ればどちらの式を使ったか分かります。

自然数は1から始まります。`false`を0、`true`を1とみなします。

```lean
example (n : ℕ) (hn : 0 < n) (b : Bool) : 0 < TextII.parityValue n b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
n は正の自然数だから 1 以上である。ビットが `false` なら番号は 2n−1 で 1 以上、`true` なら 2n で 2 以上となる。どちらも正の番号である。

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

正の自然数 n とビットの組に、2n−1 か 2n という連続した二つの番号を割り当てます。出力の偶奇を見ればどちらの式を使ったか分かります。

まず具体的な計算規則を確認します。

```lean
example (n : TextII.PosNat) : (TextII.parityMap (n, false)).val = 2 * n.val - 1 ∧ (TextII.parityMap (n, true)).val = 2 * n.val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の自然数 n に対して `false` には 2n − 1、`true` には 2n を割り当てます。真理値によって同じ番号から奇数と偶数を一つずつ作れます。

### Lean での証明

```lean
example (n : TextII.PosNat) : (TextII.parityMap (n, false)).val = 2 * n.val - 1 ∧ (TextII.parityMap (n, true)).val = 2 * n.val := by
  constructor
  rfl
  rfl
```

</details>

## 第15問　番号から元の自然数とビットが決まる

正の自然数 n とビットの組に、2n−1 か 2n という連続した二つの番号を割り当てます。出力の偶奇を見ればどちらの式を使ったか分かります。

単射性の算術的な核心を取り出します。自然数の引き算は切り詰められるので、正値性が重要です。

```lean
example (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (b c : Bool) (h : TextII.parityValue n b = TextII.parityValue m c) : n = m ∧ b = c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
奇数の番号は `false`、偶数の番号は `true` からしか作れない。したがって等しい番号のビットは一致する。残った等式は 2n−1 = 2m−1 または 2n = 2m なので n = m を得る。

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

## 第16問　単射性

`congrArg` は部分型の値を比較し、`Subtype.ext` は値の等号から部分型の等号を作ります。

```lean
example : Function.Injective TextII.parityMap := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
出力が同じなら、その自然数としての値が等しい。番号の一意性より第一成分の自然数と第二成分のビットがそれぞれ一致する。正値の証明を区別する必要はないので、もとの組は等しい。

### Lean での証明

```lean
example : Function.Injective TextII.parityMap := by
  intro p q h
  have hv := congrArg (fun k : TextII.PosNat => k.val) h
  have he := TextII.parityValueInj p.1.val q.1.val p.1.property q.1.property p.2 q.2 hv
  exact Prod.ext (Subtype.ext he.1) he.2
```

</details>

## 第17問　偶数の原像を構成する

正の自然数 n とビットの組に、2n−1 か 2n という連続した二つの番号を割り当てます。出力の偶奇を見ればどちらの式を使ったか分かります。

終域の正の偶数 y について、原像は `(y/2, true)` です。

```lean
example (y : TextII.PosNat) (h : y.val % 2 = 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の偶数 y の半分は再び正の自然数です。これを番号にし、偶数側の `true` を選べば 2 倍されて y に戻ります。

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

正の自然数 n とビットの組に、2n−1 か 2n という連続した二つの番号を割り当てます。出力の偶奇を見ればどちらの式を使ったか分かります。

終域の正の奇数 y について、原像は `((y+1)/2, false)` です。

```lean
example (y : TextII.PosNat) (h : y.val % 2 ≠ 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の奇数 y に 1 を足して半分にすると正の自然数になります。この番号と `false` の組を写せば、2 倍してから 1 を引くので y に戻ります。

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

## 第19問　全射性

正の自然数 n とビットの組に、2n−1 か 2n という連続した二つの番号を割り当てます。出力の偶奇を見ればどちらの式を使ったか分かります。

二つの原像の構成を組み合わせます。

```lean
example : Function.Surjective TextII.parityMap := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
正の番号 k を取る。偶数なら k/2 と `true`、奇数なら (k+1)/2 と `false` を組にする。どちらの商も正の自然数で、対応する式に代入すると元の k が得られる。

### Lean での証明

```lean
example : Function.Surjective TextII.parityMap := by
  intro y
  by_cases h : y.val % 2 = 0
  exact TextII.parityEvenPreimage y h
  exact TextII.parityOddPreimage y h
```

</details>

## 第20問　具体的な全単射

正の自然数 n とビットの組に、2n−1 か 2n という連続した二つの番号を割り当てます。出力の偶奇を見ればどちらの式を使ったか分かります。

これで奇数・偶数への対応が全単射であることが示せました。

```lean
example : Function.Bijective TextII.parityMap := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
正の番号の偶奇がビットを決め、そこから元の自然数も決まるので単射である。逆にすべての正の番号について、偶奇に合わせて原像を作れるので全射でもある。よって全単射である。

### Lean での証明

```lean
example : Function.Bijective TextII.parityMap := by
  exact ⟨TextII.parityInj, TextII.paritySurj⟩
```

</details>

## 第21問　長さを固定すると有限

有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

長さ0の列も一つ存在します。各位置には二つの値を選ぶことができます。

```lean
example (n : ℕ) : Finite (Fin n → Bool) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
長さ n の二値列では、各位置に対して二通りの選択肢がある。位置は有限個しかないので可能な列の総数も有限である。長さ 0 のときも空列が一つある。

### Lean での証明

```lean
example (n : ℕ) : Finite (Fin n → Bool) := by
  infer_instance
```

</details>

## 第22問　有限0–1列全体は可算

`Sigma` は長さによって第二成分の型が変化する依存和型です。数学的には可算個の有限集合の非交和です。

```lean
example : Countable TextII.BinaryWords := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
長さを一つ固定した二値列の集合は有限である。列の長さは自然数で指定できるので、長さとその長さの列との組全体は可算個の有限集合を合わせたものとなり、可算である。

### Lean での証明

```lean
example : Countable TextII.BinaryWords := by
  infer_instance
```

</details>

## 第23問　有限列の符号化を計算する

有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

`List Bool` は有限0–1列です。空列は []、先頭を追加する記法は :: です。

```lean
example : TextII.binaryCode [false, true] = 5 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
空列の符号は 0 です。末尾の `true` を付けると 2、さらに先頭の `false` を付けると 2 × 2 + 1 = 5 になります。

### Lean での証明

```lean
example : TextII.binaryCode [false, true] = 5 := by
  rfl
```

</details>

## 第24問　空でない列の符号は正

有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

空列だけが符号0になる理由を確認します。

```lean
example (b : Bool) (l : List Bool) : 0 < TextII.binaryCode (b :: l) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
先頭があれば残りの符号を 2 倍してから 1 または 2 を足します。結果は必ず正なので、空列の符号 0 と混同しません。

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

有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

先頭が違う場合を排除し、先頭が同じ場合は残りの列の符号に帰着します。

```lean
example (b c : Bool) (l r : List Bool) (h : TextII.binaryCode (b :: l) = TextII.binaryCode (c :: r)) : b = c ∧ TextII.binaryCode l = TextII.binaryCode r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
符号の奇偶から先頭の値を判別できます。同じ加数を取り除き 2 で割れば残りの符号も一致し、復元を一段進められます。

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

有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

比較対象を任意にしておくことが帰納法で重要です。

```lean
example : ∀ r : List Bool, TextII.binaryCode [] = TextII.binaryCode r → ([] : List Bool) = r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
空列と同じ符号を持つなら符号は 0 です。空でない列の符号は正なので、相手も空列に限られます。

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

有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

帰納法の仮定は任意の比較対象 r に使える形です。二つの列の残りが一致することを示します。

```lean
example (b : Bool) (l : List Bool) (ih : ∀ r : List Bool, TextII.binaryCode l = TextII.binaryCode r → l = r) : ∀ r : List Bool, TextII.binaryCode (b :: l) = TextII.binaryCode r → b :: l = r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
同じ符号から先頭の一致と残りの符号の一致を得ます。残りの列に帰納仮定を使えば、先頭を戻した列全体も一致します。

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

ゲームでは `List.rec` で帰納原理を使います。通常の `induction` を使った別解も補助教材に収録します。

```lean
example : Function.Injective TextII.binaryCode := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二つのリストが同じ符号を持つとき、空列と非空列の符号が異なることが基底になる。両方が非空なら先頭の値と残りの符号が一致する。残りに帰納法の仮定を使えば列全体が一致する。

### Lean での証明

```lean
example : Function.Injective TextII.binaryCode := by
  unfold Function.Injective
  apply TextII.listInduction
  exact TextII.binaryCodeNil
  exact TextII.binaryCodeStep
```

</details>

## 第29問　具体的な符号化による可算性

有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

可算性には自然数への単射で十分です。この符号化の全射性までは証明しません。

```lean
example : Countable (List Bool) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
空列とそれ以外の列が区別でき、空でない列では番号から先頭のビットと残りの列の番号を復元できる。したがって符号化は自然数への単射となるので、有限二値列の全体は可算である。

### Lean での証明

```lean
example : Countable (List Bool) := by
  exact TextII.binaryCodeInj.countable
```

</details>

## 第30問　有限列全体と無限列全体の違い

有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

長さに上限がない有限列全体と、一つの列自体が無限に続く無限列全体は異なります。

```lean
example : Countable (List Bool) ∧ ¬ Countable TextII.BitSeq := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有限列は長さに上限がなくても、一列ごとに一つの自然数で符号化できます。無限列全体ではどんな列挙にも対角線で漏れが作れるため、非可算になります。

### Lean での証明

```lean
example : Countable (List Bool) ∧ ¬ Countable TextII.BitSeq := by
  constructor
  exact TextII.binaryListsCountable
  exact TextII.bitSeqNotCountable
```

</details>

## 第31問　Cantorの定理と全単射の不存在

第21ワールドのCantorの定理を適切に再利用しましょう。今回は濃度の不等号ではなく等しくないことだけが目標です。

```lean
example (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
仮に集合とその冪集合の間に全単射があるとすると、その写像は特に全射である。しかし Cantor の対角集合は必ずその像から漏れる。よって全単射は存在しない。

### Lean での証明

```lean
example (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoSurj e e.surjective
```

</details>

## 第32問　Russellの逆理を二つの場合に分ける

抽象的な所属関係 E を使います。Cantorの定理では全射性を否定し、ここでは対象の存在を否定します。

```lean
example {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, ∀ x : U, E x R ↔ ¬ E x x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
条件を満たす R があるとし、自分自身に属するかで分ける。属すれば定義から属さない。属さなければ定義の逆向きから属する。両方の場合で矛盾するから R は存在しない。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, ∀ x : U, E x R ↔ ¬ E x x := by
  intro h
  rcases h with ⟨R, hR⟩
  have hself : E R R ↔ ¬ E R R := hR R
  by_cases hmem : E R R
  have hn : ¬ E R R := hself.mp hmem
  exact hn hmem
  have hp : E R R := hself.mpr hmem
  exact hmem hp
```

</details>

## 第33問　商型上の整数の加法

整数の演算を代表元の組で計算します。右辺と成分ごとに一致しなくても、同じ差を表していれば商型では等しくなります。

第26ワールドの `MyInt` と `intAdd` を再利用します。結果は整数0です。

```lean
example : TextII.intAdd (TextII.mkInt (1, 4)) (TextII.mkInt (5, 2)) = TextII.mkInt (0, 0) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
代表元の対応する成分どうしを加えると (1+5,4+2) = (6,6) を得る。両成分が等しいので差は 0 である。実際に (0,0) との交差和はともに 6 なので同じ整数を表す。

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

整数の演算を代表元の組で計算します。右辺と成分ごとに一致しなくても、同じ差を表していれば商型では等しくなります。

代表元は異なっても同値類は一致します。結果は整数−3です。

```lean
example : TextII.intMul (TextII.mkInt (2, 3)) (TextII.mkInt (4, 1)) = TextII.mkInt (0, 3) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
差の積を展開すると、代表元は (2×4+3×1,2×1+3×4) = (11,14) となる。(0,3) との交差和はどちらも 14 なので、商型では −3 を表す元に一致する。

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

符号を反転すると、もう一度反転して元に戻せます。加法と順序については各々の定義に従って保存されるかを調べてください。

符号反転が全単射であることを示す準備です。

```lean
example (n : ℤ) : -(-n) = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
n の符号を一度反転すると −n を得る。もう一度反転すると −n の加法逆元になる。−n と n の和は 0 だから、加法逆元の一意性により元の n に戻る。

### Lean での証明

```lean
example (n : ℤ) : -(-n) = n := by
  ring
```

</details>

## 第36問　符号反転は全単射

符号を反転すると、もう一度反転して元に戻せます。加法と順序については各々の定義に従って保存されるかを調べてください。

一つ前の問題の逆写像の性質で構成した `Equiv` を利用します。

```lean
example : Function.Bijective TextII.negEquiv := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
符号反転を二度行うと元の整数に戻る。したがって符号反転自身が左逆写像でも右逆写像でもあり、単射性と全射性の両方が成立する。

### Lean での証明

```lean
example : Function.Bijective TextII.negEquiv := by
  constructor
  exact TextII.negEquiv.injective
  exact TextII.negEquiv.surjective
```

</details>

## 第37問　符号反転は加法を保つ

符号を反転すると、もう一度反転して元に戻せます。加法と順序については各々の定義に従って保存されるかを調べてください。

加法を保つことを証明します。逆写像も同じ写像なので加法を保ちます。

```lean
example : TextII.PreservesAdd TextII.negEquiv := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
m+n と (−m)+(−n) の和を取る。整数の和の順序を入れ替えれば、m と −m、n と −n が相殺して 0 になる。したがって (−m)+(−n) は m+n の加法逆元である。

### Lean での証明

```lean
example : TextII.PreservesAdd TextII.negEquiv := by
  intro m n
  change -(m + n) = -m + -n
  ring
```

</details>

## 第38問　符号反転による加法同型

符号を反転すると、もう一度反転して元に戻せます。加法と順序については各々の定義に従って保存されるかを調べてください。

`Equiv` と加法保存から `AddEquiv` を構成しました。

```lean
example (m n : ℤ) : TextII.negAddEquiv (m + n) = TextII.negAddEquiv m + TextII.negAddEquiv n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
符号反転は自身を逆とする全単射であり、二つの整数の和をその像の和に送る。この二つをまとめて加法同型と見たとき、演算の保存条件を取り出せば求める等式を得る。

### Lean での証明

```lean
example (m n : ℤ) : TextII.negAddEquiv (m + n) = TextII.negAddEquiv m + TextII.negAddEquiv n := by
  exact TextII.negAddEquiv.map_add m n
```

</details>

## 第39問　符号反転は通常の順序を保たない

特定の加法同型が順序を保たないことを示します。整数が自身と順序同型でないという主張ではありません。

```lean
example : ¬ Monotone (fun n : ℤ => -n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
0 ≤ 1 である。もし符号反転が順序を保てば 0 ≤ −1 が従うが、これは成り立たない。全単射であり加法を保つという二つの性質から、順序の保存までは導けない。

### Lean での証明

```lean
example : ¬ Monotone (fun n : ℤ => -n) := by
  intro h
  have h01 : (0 : ℤ) ≤ 1 := by norm_num
  have he := h h01
  norm_num at he
```

</details>
