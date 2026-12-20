# 第13回　写像

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全34問。入力を固定してグラフを読み、出力を固定して像を調べます。写像を比較するときは、等しいことを示したいのか、異なることを示したいのかで、調べる入力の範囲が変わります。

第7・13・24・31問には紙の課題があります。解答例と Lean の模範解答は別々に開けます。[通常の Lean で試す補助教材](../Test/World13Supplement.lean) では、表の計算や入力を制限した場合の違いも確かめられます。

## 第1問　平方写像の値

`TextII.squareMap : ℝ → ℝ` は実数を受け取り、その二乗を返します。矢印の左が定義域、右が終域です。まず入力を一つ決めて、対応の規則どおりに値を求めましょう。

```lean
example : TextII.squareMap 3 = 9 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
平方写像は実数 x を x² に移します。定義に 3 を入れると 3² となり、3 × 3 = 9 です。Lean でも、`unfold` で規則を読み出し、`norm_num` で数値を計算しました。

### Lean での証明

```lean
example : TextII.squareMap 3 = 9 := by
  unfold TextII.squareMap
  norm_num
```

</details>

## 第2問　異なる入力でも同じ値

第1問の入力の符号を変えると、出力も変わるでしょうか。今度は任意の実数 x について、x と −x をそれぞれ入力した結果を比べます。

```lean
example (x : ℝ) : TextII.squareMap (-x) = TextII.squareMap x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x と −x は二乗すると同じ値になります。特に x ≠ 0 なら、異なる二つの入力が同じ出力を与えます。これと「各入力の出力が一つに決まること」は両立します。

### Lean での証明

```lean
example (x : ℝ) : TextII.squareMap (-x) = TextII.squareMap x := by
  unfold TextII.squareMap
  ring
```

</details>

## 第3問　写像のグラフの所属条件

第10回で扱う二項関係と同じように、写像の対応も順序対の集合で表せます。これを写像のグラフといいます。`f : α → β` のグラフに `(a, b)` が入るには、入力 a と出力 b の間にどんな等式が必要でしょうか。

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

第3問のグラフで、第一成分 a を固定します。第二成分の候補は何個ありますか。`∃!` は「ただ一つ存在する」という意味です。候補を挙げ、条件を満たすことと、ほかの候補もそれに等しいことを示します。

```lean
example {α β : Type*} (f : α → β) (a : α) : ∃! b : β, (a, b) ∈ TextII.graphOf f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
入力 a に対して `f a` がグラフ上の相手です。別の候補 b も `f a = b` を満たすので、等号を逆に読めば `b = f a` です。第2問のように、異なる入力がこの出力を共有することはあります。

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

写像の個数を調べる準備に、まず入力の候補を数えましょう。`Fin n` は n 未満の自然数の型です。`Finset` が有限集合を表すのに対し、`Fintype.card` では有限な型全体の元を数えます。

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

`Fin m` の各入力に `Fin n` の元を一つずつ割り当てます。ある入力に選んだ出力を、別の入力でも選べるでしょうか。入力の個数と出力の候補数のどちらが指数になるかに注目してください。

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

第6問で数えた写像を、定義域も終域も `Fin 2` の場合に調べます。二つの入力にそれぞれどんな値を割り当てられるか、まず手元で書き出してみましょう。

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

### 紙で考える課題


`Fin 2 → Fin 2` の写像をすべて挙げ、各行に `f 0` と `f 1` を書いた表を作りましょう。異なる入力の値が必ず異なる写像（単射）と、終域のどの元も値として現れる写像（全射）は、それぞれどれですか。

<details>
<summary>紙の課題の解答例を開く</summary>

`Fin 2` の元は 0 と 1 です。各入力での値を一つずつ決めると、写像全体が決まります。

| 写像 | `f 0` | `f 1` | 単射 | 全射 |
| --- | ---: | ---: | :---: | :---: |
| 常に 0 を返す | 0 | 0 | × | × |
| 入力をそのまま返す | 0 | 1 | ○ | ○ |
| 0 と 1 を入れ替える | 1 | 0 | ○ | ○ |
| 常に 1 を返す | 1 | 1 | × | × |

両端の行では異なる入力の出力が同じになり、もう一つの値が現れません。中央の二行では出力が異なり、0 も 1 も現れます。この例では単射の判定と全射の判定が一致します。

</details>

## 第8問　無限列を写像として表す

二つの値を交互に並べる無限列は、添字を入力とする写像 `ℕ → Fin 2` です。`TextII.alternating` は 0 番目から始まります。仮定から、定義のどの分岐を使えるでしょうか。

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

第8問の添字を有限型に替えると、有限列を表せます。`TextII.triple : Fin 3 → ℕ` は添字の値に 10 を足す列です。添字 1 は何番目の項でしょうか。

```lean
example : TextII.triple 1 = 11 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
この列は添字の値に 10 を加えます。添字は 0 から始まるので、1 が指定するのは第2項です。その値は 1 + 10 = 11 です。

### Lean での証明

```lean
example : TextII.triple 1 = 11 := by
  unfold TextII.triple
  decide
```

</details>

## 第10問　写像の外延性を使う

同じ定義域・終域をもつ写像 f と g が、どの入力でも同じ値を返すとします。こうした各点での等式から写像の等号を示すのが、関数の外延性です。Lean では `funext x` で入力を一つ取ります。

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

`Fin 0` には入力が一つもありません。終域が空でも、そこへの写像は作れるでしょうか。`Fin.elim0` は、存在し得ない `Fin 0` の元を引数に取って任意の型の値を返せる関数です。一意性には第10問の外延性が使えます。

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
  refine ⟨Fin.elim0, True.intro, ?_⟩
  intro g hg
  funext i
  exact Fin.elim0 i
```

</details>

## 第12問　像への所属を存在量化で読む

`f : α → β` の終域は β 全体です。その中で実際に出力される値の集合を像（値域）といい、`Set.range f` と書きます。ある値 y が像に入ることを、入力についての存在命題でどう表せますか。

```lean
example {α β : Type*} (f : α → β) (y : β) : y ∈ Set.range f ↔ ∃ x, f x = y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
y が像に入るとは、`f x = y` を満たす入力 x が少なくとも一つ存在することです。第4問では入力を固定しました。今回は出力を固定して入力を探すので、一意性は求めません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (y : β) : y ∈ Set.range f ↔ ∃ x, f x = y := by
  rfl
```

</details>

## 第13問　平方写像の像は非負の実数全体

実数を二乗して得られる値は、実数直線のどこまで広がるでしょうか。`Set.Ici (0 : ℝ)` は 0 以上の実数の集合です。出力がこの範囲を出ないことと、範囲内のどの値も得られることを分けて考えます。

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
  ext y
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

### 紙で考える課題


実数を二乗する写像で、定義域を ℝ に固定し、終域を ℝ とする場合と [0, ∞) とする場合を比べましょう。実数として得られる値の範囲は変わりますか。像が終域全体になるのはどちらですか。

<details>
<summary>紙の課題の解答例を開く</summary>

実数 x の二乗は必ず非負です。逆に y ≥ 0 なら、x = √y とすれば x² = y です。したがって、どちらの写像でも実数として得られる値はちょうど [0, ∞) です。

| 終域 | 像を実数の値で表した範囲 | 像が終域全体か |
| --- | --- | --- |
| ℝ | [0, ∞) | いいえ。例えば −1 は現れません |
| [0, ∞) | [0, ∞) | はい。任意の y ≥ 0 に対応する入力があります |

Lean では、前者の像は `Set.Ici (0 : ℝ)`、後者の像は `(Set.univ : Set TextII.NonnegReal)` です。二つの集合は型が異なります。第14問のように `.val` で実数の値を取り出して比較します。

</details>

## 第14問　終域を非負実数に変更する

第13問を踏まえ、平方写像の終域を `TextII.NonnegReal` に替えます。出力には非負性の証明が付きます。元の写像と型が異なるので、`.val` で実数の部分を取り出して比べましょう。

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

実数を二乗してから平方根を取ると、負の入力はどうなりますか。`fun x : ℝ => …` は x に式の値を返す関数です。第10問の外延性で、二つの式が同じ写像を表すか確かめましょう。

```lean
example : (fun x : ℝ => |x|) = (fun x : ℝ => Real.sqrt (x ^ 2)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
実数 x の二乗の平方根は `|x|` です。`Real.sqrt_sq_eq_abs x` の等号はゴールと向きが逆なので、`Eq.symm` で左右を入れ替えました。`(Real.sqrt_sq_eq_abs x).symm` と書いても同じです。

### Lean での証明

```lean
example : (fun x : ℝ => |x|) = (fun x : ℝ => Real.sqrt (x ^ 2)) := by
  funext x
  exact Eq.symm (Real.sqrt_sq_eq_abs x)
```

</details>

## 第16問　写像の等号から値の等号へ

第10問では各点の等式から写像の等号を示しました。逆に、すでに `h : f = g` があるとき、ある入力 x での等式を取り出すには `congrFun h x` を使います。

```lean
example {α β : Type*} (f g : α → β) (h : f = g) (x : α) : f x = g x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`congrFun h x` は二つの写像が等しいという仮定から、入力 x での値の等式を取り出します。第10問の `funext` で写像の等号を示すときは、すべての入力で値が一致することが必要でした。

### Lean での証明

```lean
example {α β : Type*} (f g : α → β) (h : f = g) (x : α) : f x = g x := by
  exact congrFun h x
```

</details>

## 第17問　恒等写像

入力をそのまま返す写像を恒等写像といい、`id` と書きます。入力 x の型が数でも集合でも、`id x` の値を求めるのに計算の規則は要るでしょうか。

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

第14問では終域を替えました。今度は定義域を S に制限します。新しい入力 x は、元の型の値 `x.val` と、S への所属の証明 `x.property` を持ちます。元の f へ渡すのはどちらでしょうか。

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

第12問の `Set.range f` では定義域全体から入力を探しました。`Set.image f S` は S の元から得られる出力の集合で、`f '' S` とも書きます。入力にどの条件が加わりますか。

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

第18問の「定義域を制限してから像を取る」と、第19問の「元の写像で S の像を取る」を比べます。S への所属の証明は、等式の左右でそれぞれどこにありますか。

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
  ext y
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

`f : α → β` の出力をそのまま `g : β → γ` の入力にできます。この二つをつないだ合成写像 `g ∘ f` に x を渡すと、最初に x を受け取るのはどちらでしょうか。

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

`TextII.addOne` は実数に 1 を足します。これを平方写像と組み合わせます。右側の写像から順にたどると、どこまでが二乗の対象になるでしょうか。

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

第22問の二つの写像を入れ替えます。今度は、どの段階で 1 が加わりますか。二つの合成で値が変わる入力があるかも考えてみましょう。

```lean
example (x : ℝ) : (TextII.addOne ∘ TextII.squareMap) x = x ^ 2 + 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x を先に二乗してから 1 を足すと x² + 1 です。第22問の (x + 1)² を展開した式と比べると、こちらには 2x の項がありません。

### Lean での証明

```lean
example (x : ℝ) : (TextII.addOne ∘ TextII.squareMap) x = x ^ 2 + 1 := by
  rfl
```

</details>

## 第24問　合成は一般に可換でない

第22・23問で得た二つの式は、すべての入力で同じ値を返すでしょうか。写像が等しいと仮定し、第16問の方法で、違いが分かる入力を探しましょう。

```lean
example : TextII.squareMap ∘ TextII.addOne ≠ TextII.addOne ∘ TextII.squareMap := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
例えば入力を 1 にすると、先に 1 を足した場合は 4、先に二乗した場合は 2 です。写像が等しければこの入力でも値は一致するはずなので、二つの合成は異なります。

### Lean での証明

```lean
example : TextII.squareMap ∘ TextII.addOne ≠ TextII.addOne ∘ TextII.squareMap := by
  intro h
  have hval := congrFun h 1
  simp only [Function.comp_apply, TextII.squareMap, TextII.addOne] at hval
  norm_num at hval
```

</details>

### 紙で考える課題


実数上で f(x) = x + 1、g(x) = x² とします。x = 0, 1, −1 のそれぞれで (g ∘ f)(x) と (f ∘ g)(x) を計算し、表にしましょう。二つの写像が異なることを判断するには、どの行だけで十分ですか。

<details>
<summary>紙の課題の解答例を開く</summary>

g ∘ f では足してから二乗し、f ∘ g では二乗してから足します。

| x | (g ∘ f)(x) = (x + 1)² | (f ∘ g)(x) = x² + 1 |
| ---: | ---: | ---: |
| 0 | 1 | 1 |
| 1 | 4 | 2 |
| −1 | 0 | 2 |

x = 1 の行だけで二つの写像が異なると分かります。x = −1 の行だけでも十分です。x = 0 の行で分かるのは、その入力で値が一致することだけです。写像の等号を主張するには、すべての入力で値が一致する必要があります。

</details>

## 第25問　合成の結合律

第24問では作用する順番を入れ替えました。今度は f、g、h の順を保ったまま、どの二つを先に合成するかだけを変えます。入力の通り道は変わるでしょうか。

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

第17問の恒等写像を f の左に置きます。`f : α → β` のとき、ここで使う `id` はどの型の元を受け取るでしょうか。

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

今度は `id` を f の右に置きます。第26問とは恒等写像が作用する場所が違います。最初の入力が f に届くまでを追ってみましょう。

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

第13問の平方写像の出力から一律に 1 を引いた写像が `TextII.shiftedSquare` です。像の下端はどこに移るでしょうか。その下端を含め、それより上の値がすべて得られることも示しましょう。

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
  ext y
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

第28問の写像の定義域を非負の実数に限ります。負の入力を除いても同じ像が得られるでしょうか。今回は出力を作る入力と、その入力が非負である証明を一緒に用意します。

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
  ext y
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

第28・29問では、得られる出力の範囲が同じでした。では、一つの出力を与える入力の個数も同じでしょうか。まず実数全体で、同じ値を返す異なる入力を探します。

```lean
example : ∃ a b : ℝ, a ≠ b ∧ TextII.shiftedSquare a = TextII.shiftedSquare b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
例えば 1 と −1 は異なる実数ですが、二乗するとどちらも 1 です。そこから 1 を引くと出力はともに 0 になります。この二つの入力のうち、負の方は第29問の定義域にはありません。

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

第30問と違って、今度の入力はどちらも非負です。出力が一致するとき、二乗する前の値まで一致すると言えるのはなぜでしょうか。`a.property` と `b.property` を使う箇所に注目しましょう。

```lean
example (a b : TextII.NonnegReal) (h : TextII.shiftedRestricted a = TextII.shiftedRestricted b) : a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
出力が等しければ両辺に 1 を足して a² = b² を得ます。両辺の平方根を取ると |a| = |b| です。両方が非負なので a = b と分かります。第29問と合わせると、制限によって像を保ちながら値の重複をなくせたことになります。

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

### 紙で考える課題


x² − 1 を返す写像の定義域を [0, ∞) から [−1, ∞) に広げます。「値が等しければ入力も等しい」という主張に対する反例を一組挙げ、二つの入力がどちらも定義域に入ることを確認しましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

例えば −1 と 1 を選びます。−1 は左端で、1 も −1 以上です。二つはどちらも [−1, ∞) に属し、互いに異なります。

- (−1)² − 1 = 0
- 1² − 1 = 0

同じ 0 を返すので反例になっています。第31問の証明では、二乗の等式から平方根を取るとまず絶対値が一致します。定義域を広げた後は、絶対値を外すための非負性を両方の入力に使えません。

</details>

## 第32問　二倍してから足す

ここからは `TextII.doubleMap` で実数を二倍します。第22問のように一つの入力を追い、今度は合成を一つの式で書いた写像と比較しましょう。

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

第32問とは順序を入れ替え、先に 1 を足します。二倍する操作は、先に加えた 1 にも作用するでしょうか。合成を開いた式と右辺の式を見比べましょう。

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

第32・33問の結果を比べると、二つの合成の違いはどこに現れますか。第24問と同じ考えで、写像が等しいという仮定から矛盾を導きましょう。

```lean
example : TextII.addOne ∘ TextII.doubleMap ≠ TextII.doubleMap ∘ TextII.addOne := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二つの合成が等しければ、例えば 0 を入力しても値は等しいはずです。二倍してから 1 を足すと 1、1 を足してから二倍すると 2 なので矛盾します。結合律が保証するのは括弧を付け替えられることで、写像を入れ替えると結果は変わり得ます。

### Lean での証明

```lean
example : TextII.addOne ∘ TextII.doubleMap ≠ TextII.doubleMap ∘ TextII.addOne := by
  intro h
  have hv := congrFun h 0
  simp only [Function.comp_apply, TextII.addOne, TextII.doubleMap] at hv
  norm_num at hv
```

### 第13回のまとめ

#### 入力から見るグラフ、出力から見る像
写像を指定するのは定義域・終域・対応の三つです。グラフで入力 a を固定すれば相手は `f a` だけです。出力 y を固定したとき、対応する入力が一つでもあれば y は像に入ります。平方写像の終域を非負の実数に替えると、実数として得られる値は同じまま、像が終域全体になります。

#### 写像が等しいことと異なること
`funext x` で任意の x における値の一致を示すと、二つの写像は等しいと分かります。逆に `h : f = g` からは `congrFun h x` で値の等式が得られます。値が異なる入力が一つでもあれば、それが反例になります。

#### 合成の順序
`g ∘ f` は f を先に計算します。三つの写像をつなぐときは括弧を付け替えられますが、二乗と加算の例のように、作用する順序を入れ替えると結果が変わることがあります。

#### 制限と単射
定義域を S に制限した写像の像は、元の写像による S の像です。x² − 1 の例では、入力を非負に限っても像は [−1, ∞) のままで、異なる入力が同じ値を取ることはなくなりました。この性質が第14回で学ぶ単射です。

この回では、必要な入力を具体的に作り、写像が異なることも反例を一つ挙げて示しました。これらの証明で排中律による場合分けは使いませんでした。

</details>
