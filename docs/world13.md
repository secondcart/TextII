# 第13回　写像

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全34問。定義域・終域を指定し、関数の等号や合成を示すことが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World13Supplement.lean)

## 第1問　平方写像の値

写像の型には定義域と終域が含まれます。`squareMap` は実数から実数への写像で、入力 x に x² を対応させます。

```lean
example : TextII.squareMap 3 = 9 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
平方写像は、入力された実数をそれ自身と掛けた値を返す。定義の x に 3 を代入すると 3² = 3 × 3 = 9 である。定義を開く段階と、数値を計算する段階が分かれている。

### Lean での証明

```lean
example : TextII.squareMap 3 = 9 := by
  unfold TextII.squareMap
  norm_num
```

</details>

## 第2問　異なる入力でも同じ値

写像のグラフでは、第一成分を入力と決めると第二成分はただ一つに決まります。入力と出力を取り違えないようにします。

一つの入力に一つの出力が対応しますが、異なる入力が同じ出力を持っても構いません。

```lean
example (x : ℝ) : TextII.squareMap (-x) = TextII.squareMap x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x と −x を平方すると同じ値です。一つの入力に一つの出力が定まっていても、出力から入力を一意に戻せるとは限りません。

### Lean での証明

```lean
example (x : ℝ) : TextII.squareMap (-x) = TextII.squareMap x := by
  unfold TextII.squareMap
  ring
```

</details>

## 第3問　写像のグラフの所属条件

`graphOf f` は第一成分 a と第二成分 f a が対応する順序対の集合です。第10ワールドの二項関係の具体例です。

```lean
example {α β : Type*} (f : α → β) (a : α) (b : β) : (a, b) ∈ TextII.graphOf f ↔ f a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
グラフの点 (x, y) は入力 x とその出力を組にしたものです。所属を確かめるには y が f x に等しいかを調べれば十分です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (a : α) (b : β) : (a, b) ∈ TextII.graphOf f ↔ f a = b := by
  rfl
```

</details>

## 第4問　グラフでは出力がただ一つ存在する

一意存在 ∃! は証人・条件の成立・証人の一意性を要求します。異なる入力の出力を比較する命題ではありません。

```lean
example {α β : Type*} (f : α → β) (a : α) : ∃! b : β, (a, b) ∈ TextII.graphOf f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
入力 x を決めると、f x がグラフ上の相手として存在します。ほかの相手も f x に等しいので、出力はちょうど一つです。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (a : α) : ∃! b : β, (a, b) ∈ TextII.graphOf f := by
  refine ⟨f a, ?_, ?_⟩
  rfl
  intro b hb
  exact hb.symm
```

</details>

## 第5問　有限型の要素数

`Fin n` は0から n−1 までの n 個の元を持つ型です。`Finset` は有限集合を表し、`Fintype` は型全体が有限であることを表す仕組みです。

```lean
example : Fintype.card (Fin 3) = 3 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Fin n` の元は 0 以上 n 未満の自然数です。0 から数え始めるため、上端の n を含めずにちょうど n 個になります。

### Lean での証明

```lean
example : Fintype.card (Fin 3) = 3 := by
  simp only [Fintype.card_fin]
```

</details>

## 第6問　有限型間の写像の個数

入力 m 個それぞれに n 個の出力を独立に選べるので、写像は n^m 個です。今回は既存定理を使います。

```lean
example (m n : ℕ) : Fintype.card (Fin m → Fin n) = n ^ m := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各入力について出力を独立に選べます。入力が m 個、出力候補が n 個なら、写像の数は n を m 回掛けた nᵐ 個です。

### Lean での証明

```lean
example (m n : ℕ) : Fintype.card (Fin m → Fin n) = n ^ m := by
  simp only [Fintype.card_fun, Fintype.card_fin]
```

</details>

## 第7問　二元集合間の写像は四つ

二つの入力の出力はそれぞれ0または1です。組合せは (0,0)、(0,1)、(1,0)、(1,1) の四つです。

```lean
example : Fintype.card (Fin 2 → Fin 2) = 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの入力のそれぞれに二通りの値を指定できます。同じ値を二度選ぶ定値写像も含めると、全部で四通りです。

### Lean での証明

```lean
example : Fintype.card (Fin 2 → Fin 2) = 4 := by
  exact TextII.finiteMapCard 2 2
```

</details>

## 第8問　無限列を写像として表す

無限列は自然数から値の型への写像です。Leanの添字は0始まりです。`alternating` は偶数番目に0、奇数番目に1を返します。

```lean
example (n : ℕ) (h : n % 2 = 0) : TextII.alternating n = 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
列を自然数からの写像と見ると、偶数番目の値を求める作業は、添字を 2 で割った余りが 0 の枝を選ぶことです。

### Lean での証明

```lean
example (n : ℕ) (h : n % 2 = 0) : TextII.alternating n = 0 := by
  unfold TextII.alternating
  simp [h]
```

</details>

## 第9問　有限列を写像として表す

`triple : Fin 3 → ℕ` は列 (10,11,12) です。添字1は第二項を指します。

```lean
example : TextII.triple 1 = 11 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
この三項の列は、添字 i の値に 10 を加える関数である。添字は 0 から始まるので、1 は二番目の項を指定する。その値は 1+10 = 11 になる。

### Lean での証明

```lean
example : TextII.triple 1 = 11 := by
  unfold TextII.triple
  decide
```

</details>

## 第10問　写像の外延性を使う

集合の外延性は所属条件を比較します。写像の外延性 `funext` は、同じ定義域・終域を持つ写像について各入力の値を比較します。

```lean
example {α β : Type*} (f g : α → β) (h : ∀ x, f x = g x) : f = g := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
任意の入力 x で f x = g x が成り立てば、二つの関数は等しいといえます。これが関数の外延性です。

### Lean での証明

```lean
example {α β : Type*} (f g : α → β) (h : ∀ x, f x = g x) : f = g := by
  funext x
  exact h x
```

</details>

## 第11問　空の定義域からの写像は一つ

定義域が空なら出力の選択肢はありません。`Fin.elim0` は `Fin 0` の元が存在しないことから任意の型の値を導きます。終域が空の場合も成立します。

```lean
example {β : Type*} : ∃! f : Fin 0 → β, True := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
空の定義域には二つの写像の値が食い違う入力がありません。したがってどの二写像も各点で一致し、写像として等しくなります。

### Lean での証明

```lean
example {β : Type*} : ∃! f : Fin 0 → β, True := by
  refine ⟨fun i => Fin.elim0 i, True.intro, ?_⟩
  intro g hg
  funext i
  exact Fin.elim0 i
```

</details>

## 第12問　像への所属を存在量化で読む

二つの写像を比較するときは同一の入力を、値域を調べるときは与えられた出力を出発点にします。

終域は型 β 全体ですが、像は実際に値として現れる元の集合です。

```lean
example {α β : Type*} (f : α → β) (y : β) : y ∈ Set.range f ↔ ∃ x, f x = y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
y が像に入るとは、出力が y となる入力が少なくとも一つあることです。入力が何通りあるかは問われません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (y : β) : y ∈ Set.range f ↔ ∃ x, f x = y := by
  rfl
```

</details>

## 第13問　平方写像の像は非負の実数全体

平方写像の終域は実数全体ですが、像は非負の実数全体です。二方向の包含に対応する証明をします。

```lean
example : Set.range TextII.squareMap = Set.Ici (0 : ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
平方は常に非負です。逆に非負の実数 y には平方根があり、その平方は y です。両方向から像の範囲が決まりました。

### Lean での証明

```lean
example : Set.range TextII.squareMap = Set.Ici (0 : ℝ) := by
  apply Set.ext
  intro y
  change (∃ x : ℝ, x ^ 2 = y) ↔ 0 ≤ y
  constructor
  intro hy
  rcases hy with ⟨x, hx⟩
  have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x
  rw [hx] at hnonneg
  exact hnonneg
  intro hy
  refine ⟨Real.sqrt y, ?_⟩
  exact Real.sq_sqrt hy
```

</details>

## 第14問　終域を非負実数に変更する

`squareToNonneg` の終域 `NonnegReal` は非負性の証明を持つ部分型です。`squareMap` の終域は ℝ です。型が異なるので二つの写像をそのまま等号で比較できません。

```lean
example (x : ℝ) : (TextII.squareToNonneg x).val = TextII.squareMap x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
終域を非負実数にすると、出力には値と非負性の証明が組になります。数値の部分を取り出すと元の平方写像と同じです。

### Lean での証明

```lean
example (x : ℝ) : (TextII.squareToNonneg x).val = TextII.squareMap x := by
  rfl
```

</details>

## 第15問　式が異なっても等しい写像

二つの写像を比較するときは同一の入力を、値域を調べるときは与えられた出力を出発点にします。

実数の絶対値と平方の平方根は同じ値を返します。外延性により二つの写像の等号を示します。

```lean
example : (fun x : ℝ => |x|) = (fun x : ℝ => Real.sqrt (x ^ 2)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x² の平方根は必ず非負なので、x が負のときにも成り立つ式は √(x²) = |x| です。各点での等式から写像が一致します。

### Lean での証明

```lean
example : (fun x : ℝ => |x|) = (fun x : ℝ => Real.sqrt (x ^ 2)) := by
  funext x
  exact (Real.sqrt_sq_eq_abs x).symm
```

</details>

## 第16問　写像の等号から値の等号へ

`congrArg` は等号の両辺に同じ関数を適用します。ここでは写像を受け取り入力 x における値を返す関数を使います。

```lean
example {α β : Type*} (f g : α → β) (h : f = g) (x : α) : f x = g x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
等しい二写像を一つの入力 x で評価すれば、得られる値も等しくなります。関数の外延性と逆向きの使い方です。

### Lean での証明

```lean
example {α β : Type*} (f g : α → β) (h : f = g) (x : α) : f x = g x := by
  exact congrArg (fun k : α → β => k x) h
```

</details>

## 第17問　恒等写像

部分型の元 x は、値 `x.val` と条件の証明 `x.property` を持ちます。写像に渡す値と所属を示す証拠を区別しましょう。

恒等写像 `id` は入力と出力が同じ写像です。

```lean
example {α : Type*} (x : α) : id x = x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
恒等写像はどの入力もそのまま返します。この一点ごとの等式が、合成の際に恒等写像を取り除ける理由です。

### Lean での証明

```lean
example {α : Type*} (x : α) : id x = x := by
  rfl
```

</details>

## 第18問　部分型による写像の制限

制限は定義域を S の元からなる部分型に変更し、終域を維持します。`x.val` は元の型の値、`x.property` は所属証明です。

```lean
example {α β : Type*} (f : α → β) (S : Set α) (x : {x : α // x ∈ S}) : TextII.restrictTo f S x = f x.val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
定義域を S に制限すると、入力には S への所属の証明が付きます。計算にはその元の値だけを使うので、制限前と同じ出力です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (S : Set α) (x : {x : α // x ∈ S}) : TextII.restrictTo f S x = f x.val := by
  rfl
```

</details>

## 第19問　部分集合の像の所属条件

部分型の元 x は、値 `x.val` と条件の証明 `x.property` を持ちます。写像に渡す値と所属を示す証拠を区別しましょう。

`range` は定義域全体の像、`image` は部分集合の像です。

```lean
example {α β : Type*} (f : α → β) (S : Set α) (y : β) : y ∈ Set.image f S ↔ ∃ x ∈ S, f x = y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
S の像に y が入るには、f x = y を満たす入力を S の中で見つける必要があります。定義域全体の像に比べて所属条件が一つ増えます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (S : Set α) (y : β) : y ∈ Set.image f S ↔ ∃ x ∈ S, f x = y := by
  rfl
```

</details>

## 第20問　制限した写像の像と部分集合の像

二つの集合の像の証人は数学的には同じ入力ですが、部分型では入力と所属証明を一つにまとめています。

```lean
example {α β : Type*} (f : α → β) (S : Set α) : Set.range (TextII.restrictTo f S) = Set.image f S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
制限写像の値 y には入力 x があり、x の値は S に属します。よって y は S の像に入ります。逆に S の元と所属の証明を組にすれば制限写像の入力が作れ、同じ y を出力します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (S : Set α) : Set.range (TextII.restrictTo f S) = Set.image f S := by
  apply Set.ext
  intro y
  constructor
  intro h
  rcases h with ⟨x, hx⟩
  exact ⟨x.val, x.property, hx⟩
  intro h
  rcases h with ⟨x, hxS, hx⟩
  exact ⟨⟨x, hxS⟩, hx⟩
```

</details>

## 第21問　写像の合成の定義

g ∘ f は f を先に作用させ、その出力に g を作用させます。f の終域と g の定義域が一致しています。

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (x : α) : (g ∘ f) x = g (f x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
合成 g ∘ f では x をまず f に入れ、その出力を g に渡します。右側の写像が先に作用します。

### Lean での証明

```lean
example {α β γ : Type*} (f : α → β) (g : β → γ) (x : α) : (g ∘ f) x = g (f x) := by
  rfl
```

</details>

## 第22問　足してから二乗する

右にある `addOne` が入力に 1 を足し、その値を `squareMap` が受け取ります。括弧を付ける位置に注意しましょう。

```lean
example (x : ℝ) : (TextII.squareMap ∘ TextII.addOne) x = (x + 1) ^ 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x は最初に x+1 に移り、その値を二乗すると (x+1)² です。展開すれば x²+2x+1 です。先に 1 を足したことが、交差項 2x にも現れています。

### Lean での証明

```lean
example (x : ℝ) : (TextII.squareMap ∘ TextII.addOne) x = (x + 1) ^ 2 := by
  rfl
```

</details>

## 第23問　二乗してから足す

今度は `squareMap` を先に適用します。x = 1 で試し、前の問題の答えと比べましょう。

```lean
example (x : ℝ) : (TextII.addOne ∘ TextII.squareMap) x = x ^ 2 + 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
入力 x を二乗して x² を得てから 1 を足すので、合成の値は x²+1 です。x=1 ではこちらの値が 2、先に 1 を足す合成の値が 4 となり、順序の違いが分かります。

### Lean での証明

```lean
example (x : ℝ) : (TextII.addOne ∘ TextII.squareMap) x = x ^ 2 + 1 := by
  rfl
```

</details>

## 第24問　合成は一般に可換でない

`g ∘ f` は f を先に計算します。写像の等号を示すには、入力を一つ固定して出力が等しくなる理由を探します。

写像が異なることを示すには、値が異なる入力を一つ選べば十分です。

```lean
example : TextII.squareMap ∘ TextII.addOne ≠ TextII.addOne ∘ TextII.squareMap := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1 に対し、1 を足してから平方すると 4、平方してから 1 を足すと 2 です。一つの入力で値が違うので二つの合成は異なります。

### Lean での証明

```lean
example : TextII.squareMap ∘ TextII.addOne ≠ TextII.addOne ∘ TextII.squareMap := by
  intro h
  have hval := congrArg (fun k : ℝ → ℝ => k 1) h
  simp only [Function.comp_apply, TextII.squareMap, TextII.addOne] at hval
  norm_num at hval
```

</details>

## 第25問　合成の結合律

括弧の付け方を変えても作用順序 f、g、h は変わりません。定義上 `rfl` でも証明できますが、ここでは数学的証明に沿います。

```lean
example {α β γ δ : Type*} (f : α → β) (g : β → γ) (h : γ → δ) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
三つの写像の合成は、どちらの括弧付けでも同じ順序で入力を渡します。各点で同じ値を返すので、括弧の位置は結果に影響しません。

### Lean での証明

```lean
example {α β γ δ : Type*} (f : α → β) (g : β → γ) (h : γ → δ) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  funext x
  rfl
```

</details>

## 第26問　恒等写像との合成：左

`g ∘ f` は f を先に計算します。写像の等号を示すには、入力を一つ固定して出力が等しくなる理由を探します。

終域の恒等写像を f の後に作用させます。

```lean
example {α β : Type*} (f : α → β) : id ∘ f = f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
f の出力を恒等写像に渡しても値は変わりません。したがって終域側の恒等写像を左から合成すると f が残ります。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : id ∘ f = f := by
  funext x
  rfl
```

</details>

## 第27問　恒等写像との合成：右

`g ∘ f` は f を先に計算します。写像の等号を示すには、入力を一つ固定して出力が等しくなる理由を探します。

定義域の恒等写像を f の前に作用させます。

```lean
example {α β : Type*} (f : α → β) : f ∘ id = f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
定義域の恒等写像を先に通しても f に届く入力は同じです。右からの合成でも元の写像が残ります。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : f ∘ id = f := by
  funext x
  rfl
```

</details>

## 第28問　元の写像の像

f(x)=x²−1 の像を求めます。平方の非負性と、y+1 の平方根を証人に選ぶことが核心です。

```lean
example : Set.range TextII.shiftedSquare = Set.Ici (-1 : ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x² は非負なので x²−1 は −1 以上です。逆に y ≥ −1 なら y+1 の平方根を入力に選べます。その平方は y+1 なので求める出力 y が得られます。

### Lean での証明

```lean
example : Set.range TextII.shiftedSquare = Set.Ici (-1 : ℝ) := by
  apply Set.ext
  intro y
  change (∃ x : ℝ, x ^ 2 - 1 = y) ↔ -1 ≤ y
  constructor
  intro hy
  rcases hy with ⟨x, hx⟩
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  linarith
  intro hy
  have hnonneg : 0 ≤ y + 1 := by linarith
  refine ⟨Real.sqrt (y + 1), ?_⟩
  rw [Real.sq_sqrt hnonneg]
  ring
```

</details>

## 第29問　制限した写像の像

定義域を非負実数に制限しても終域は実数です。内側の山括弧は部分型、外側は存在命題の証明を作ります。

```lean
example : Set.range TextII.shiftedRestricted = Set.Ici (-1 : ℝ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
非負の x に対しても x²−1 ≥ −1 です。任意の y ≥ −1 に対し √(y+1) は非負なので、制限した定義域に入ります。この入力の出力は y であり、像は変わりません。

### Lean での証明

```lean
example : Set.range TextII.shiftedRestricted = Set.Ici (-1 : ℝ) := by
  apply Set.ext
  intro y
  simp only [Set.mem_range, Set.mem_Ici, TextII.shiftedRestricted, TextII.shiftedSquare]
  constructor
  intro hy
  rcases hy with ⟨x, hx⟩
  have hn : 0 ≤ x.val ^ 2 := sq_nonneg x.val
  linarith
  intro hy
  have hnonneg : 0 ≤ y + 1 := by linarith
  refine ⟨⟨Real.sqrt (y + 1), Real.sqrt_nonneg _⟩, ?_⟩
  rw [Real.sq_sqrt hnonneg]
  ring
```

</details>

## 第30問　異なる入力が同じ値を取る

平方写像を下に 1 だけずらします。定義域を非負の実数に制限すると、負の入力を取り除いても像は変わらないでしょうか。

異なる二つの実数が同じ値を取る例を構成します。

```lean
example : ∃ a b : ℝ, a ≠ b ∧ TextII.shiftedSquare a = TextII.shiftedSquare b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
異なる二つの入力 1 と −1 で、平方はどちらも 1 です。そこから 1 を引くと出力はともに 0 になります。よって実数全体の上では異なる入力の値が一致し得ます。

### Lean での証明

```lean
example : ∃ a b : ℝ, a ≠ b ∧ TextII.shiftedSquare a = TextII.shiftedSquare b := by
  refine ⟨1, -1, ?_, ?_⟩
  norm_num
  unfold TextII.shiftedSquare
  norm_num
```

</details>

## 第31問　制限後は値の一致から入力の一致

平方写像を下に 1 だけずらします。定義域を非負の実数に制限すると、負の入力を取り除いても像は変わらないでしょうか。

一般には平方の等号から元の等号は従いません。ここでは入力が非負であることを使います。

```lean
example (a b : TextII.NonnegReal) (h : TextII.shiftedRestricted a = TextII.shiftedRestricted b) : a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
出力が等しければ双方に 1 を足して a² = b² を得ます。a,b は非負なので a = b です。入力の符号が分かっているために、平方から元の値を復元できます。

### Lean での証明

```lean
example (a b : TextII.NonnegReal) (h : TextII.shiftedRestricted a = TextII.shiftedRestricted b) : a = b := by
  change a.val ^ 2 - 1 = b.val ^ 2 - 1 at h
  have hs : a.val ^ 2 = b.val ^ 2 := by linarith
  have hroot := congrArg Real.sqrt hs
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hroot
  apply Subtype.ext
  exact hroot
```

</details>

## 第32問　二倍してから足す

倍にする操作と 1 を足す操作を比べます。結合する順序と、関数を適用する順序は区別しましょう。

f(x)=2x、g(x)=x+1 とします。まず f、次に g を適用します。

```lean
example : TextII.addOne ∘ TextII.doubleMap = (fun x : ℝ => 2 * x + 1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
入力 x をまず 2 倍すると 2x です。その出力に 1 を足すと 2x+1 です。任意の x で同じ出力が得られるので、関数の外延性から二つの関数は一致します。

### Lean での証明

```lean
example : TextII.addOne ∘ TextII.doubleMap = (fun x : ℝ => 2 * x + 1) := by
  funext x
  rfl
```

</details>

## 第33問　足してから二倍する

倍にする操作と 1 を足す操作を比べます。結合する順序と、関数を適用する順序は区別しましょう。

今度は g、次に f を作用させます。

```lean
example : TextII.doubleMap ∘ TextII.addOne = (fun x : ℝ => 2 * x + 2) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
先に 1 を加え、次にその全体を 2 倍すると 2(x+1) = 2x+2 です。どの実数 x でも成立するので、関数としての等号を得ます。

### Lean での証明

```lean
example : TextII.doubleMap ∘ TextII.addOne = (fun x : ℝ => 2 * x + 2) := by
  funext x
  change 2 * (x + 1) = 2 * x + 2
  ring
```

</details>

## 第34問　二つの合成写像は異なる

倍にする操作と 1 を足す操作を比べます。結合する順序と、関数を適用する順序は区別しましょう。

全ての入力で一致することと、一つの反例があることを使い分けます。

```lean
example : TextII.addOne ∘ TextII.doubleMap ≠ TextII.doubleMap ∘ TextII.addOne := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二つの関数が等しければ、0 を入力した結果も等しくなるはずです。ところが一方は 1、他方は 2 です。一つの入力で違いが見つかれば、関数が異なることが従います。

### Lean での証明

```lean
example : TextII.addOne ∘ TextII.doubleMap ≠ TextII.doubleMap ∘ TextII.addOne := by
  intro h
  have hv := congrArg (fun k : ℝ → ℝ => k 0) h
  change 2 * (0 : ℝ) + 1 = 2 * (0 + 1) at hv
  norm_num at hv
```

</details>
