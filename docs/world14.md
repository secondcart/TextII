# 第14回　単射・全射・全単射

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全32問。単射・全射と逆写像の関係を証明することが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World14Supplement.lean)

## 第1問　単射の定義を読む

単射性は、出力の等号から入力の等号を導く性質です。Leanでは入力は暗黙引数ですが、`intro` で導入できます。

```lean
example {α β : Type*} (f : α → β) (h : ∀ a b, f a = f b → a = b) : Function.Injective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
出力が等しい二つの入力を取ったとき、その二つが必ず一致することが単射性です。出力から入力を区別できるかを調べています。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (h : ∀ a b, f a = f b → a = b) : Function.Injective f := by
  intro a b hab
  exact h a b hab
```

</details>

## 第2問　一次写像は単射

`affine` は実数を 2x+1 に対応させる写像です。出力の等号から入力の等号を導きます。

```lean
example : Function.Injective TextII.affine := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2a + 1 = 2b + 1 の両辺から 1 を引き、0 でない 2 で割れば a = b です。これで異なる実数が同じ値に写らないと分かります。

### Lean での証明

```lean
example : Function.Injective TextII.affine := by
  intro a b hab
  change 2 * a + 1 = 2 * b + 1 at hab
  linarith
```

</details>

## 第3問　全射の定義を読む

単射は同じ出力を生む入力が高々一つであること、全射は各出力に少なくとも一つ入力があることです。

全射性は終域のすべての元に対して入力が存在する性質です。入力は出力 y に応じて選べます。

```lean
example {α β : Type*} (f : α → β) (h : ∀ y : β, ∃ x : α, f x = y) : Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
全射性ではまず終域の y が任意に指定されます。それから f x = y を満たす x を探すため、入力は y に応じて選べます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (h : ∀ y : β, ∃ x : α, f x = y) : Function.Surjective f := by
  intro y
  exact h y
```

</details>

## 第4問　一次写像は全射

単射は同じ出力を生む入力が高々一つであること、全射は各出力に少なくとも一つ入力があることです。

出力 y を指定されたとき、どの入力から y に到達するかを考えます。

```lean
example : Function.Surjective TextII.affine := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
任意の実数 y に対し、x = (y − 1)/2 とすれば 2x + 1 = y です。方程式を逆に解いた式が全射性の証人になります。

### Lean での証明

```lean
example : Function.Surjective TextII.affine := by
  intro y
  refine ⟨(y - 1) / 2, ?_⟩
  change 2 * ((y - 1) / 2) + 1 = y
  ring
```

</details>

## 第5問　全射と像が終域に一致すること

単射は同じ出力を生む入力が高々一つであること、全射は各出力に少なくとも一つ入力があることです。

第13ワールドの像 `Set.range` を用いて全射の定義を別の形で表現します。

```lean
example {α β : Type*} (f : α → β) : Function.Surjective f ↔ Set.range f = Set.univ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
像には出力として実現する値がすべて入ります。終域のどの値にも原像があるという全射性は、像が終域全体になることと同値です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : Function.Surjective f ↔ Set.range f = Set.univ := by
  constructor
  intro hf
  apply Set.ext
  intro y
  constructor
  intro hy
  exact True.intro
  intro hy
  exact hf y
  intro h
  intro y
  have hy : y ∈ (Set.univ : Set β) := True.intro
  rw [← h] at hy
  exact hy
```

</details>

## 第6問　平方写像の二つの値

単射は同じ出力を生む入力が高々一つであること、全射は各出力に少なくとも一つ入力があることです。

単射でないことを示す反例を準備します。1 と -1 は異なる入力です。

```lean
example : TextII.squareMap 1 = TextII.squareMap (-1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1 と −1 は異なる実数ですが、平方はどちらも 1 です。平方を取ると元の数の符号が失われます。

### Lean での証明

```lean
example : TextII.squareMap 1 = TextII.squareMap (-1) := by
  unfold TextII.squareMap
  norm_num
```

</details>

## 第7問　平方写像は単射でない

異なる入力 1 と -1 が同じ値を取ることを使います。`hf` の暗黙引数は出力の等号から推論されます。

```lean
example : ¬ Function.Injective TextII.squareMap := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
単射と仮定すると、平方の等しい 1 と −1 が等しいことになります。この矛盾から実数全体での単射性が否定されます。

### Lean での証明

```lean
example : ¬ Function.Injective TextII.squareMap := by
  intro hf
  have hbad : (1 : ℝ) = -1 := hf TextII.squareEqualValues
  norm_num at hbad
```

</details>

## 第8問　平方写像は全射でない

単射は同じ出力を生む入力が高々一つであること、全射は各出力に少なくとも一つ入力があることです。

終域は実数全体ですが、平方写像の像は非負の実数です。

```lean
example : ¬ Function.Surjective TextII.squareMap := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
−1 を出力する実数があるなら、その平方は負になります。平方は常に非負なので、終域にある −1 に原像はありません。

### Lean での証明

```lean
example : ¬ Function.Surjective TextII.squareMap := by
  intro hf
  rcases hf (-1) with ⟨x, hx⟩
  change x ^ 2 = -1 at hx
  have hn : 0 ≤ x ^ 2 := sq_nonneg x
  linarith
```

</details>

## 第9問　一次写像は全単射

単射は同じ出力を生む入力が高々一つであること、全射は各出力に少なくとも一つ入力があることです。

二つの性質を別々に証明してから、一つの全単射性の証明にまとめます。

```lean
example : Function.Bijective TextII.affine := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各 y の原像は、全射性から少なくとも一つ、単射性から高々一つです。したがって一次写像は全単射です。

### Lean での証明

```lean
example : Function.Bijective TextII.affine := by
  constructor
  exact TextII.affineInjective
  exact TextII.affineSurjective
```

</details>

## 第10問　全単射と入力の一意存在

単射は同じ出力を生む入力が高々一つであること、全射は各出力に少なくとも一つ入力があることです。

全単射では出力ごとに入力がただ一つ存在します。第4ワールドの一意存在量化を再利用します。

```lean
example {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∀ y : β, ∃! x : α, f x = y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
出力ごとの原像の存在が全射性、存在する原像が一つに限られることが単射性を与えます。合わせた条件が一意存在です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∀ y : β, ∃! x : α, f x = y := by
  constructor
  intro hf y
  rcases hf with ⟨hi, hs⟩
  rcases hs y with ⟨x, hx⟩
  refine ⟨x, hx, ?_⟩
  intro z hz
  have heq : f z = f x := hz.trans hx.symm
  exact hi heq
  intro h
  constructor
  intro a b hab
  rcases h (f a) with ⟨x, hx, huniq⟩
  have ha : a = x := huniq a rfl
  have hb : b = x := huniq b hab.symm
  exact ha.trans hb.symm
  intro y
  rcases h y with ⟨x, hx, huniq⟩
  exact ⟨x, hx⟩
```

</details>

## 第11問　一次写像の逆：左から合成

一次写像の逆の候補は y ↦ (y-1)/2 です。まず `g ∘ f = id` を確認します。

```lean
example : TextII.affineInv ∘ TextII.affine = id := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
先に 2 倍して 1 を足し、その後 1 を引いて 2 で割ると入力が戻ります。定義域側での恒等写像を確かめたことになります。

### Lean での証明

```lean
example : TextII.affineInv ∘ TextII.affine = id := by
  funext x
  change (2 * x + 1 - 1) / 2 = x
  ring
```

</details>

## 第12問　一次写像の逆：右から合成

`g (f x) = x` は入力を取り戻す条件、`f (g y) = y` は目的の出力を実現する条件です。どちらから使えるか考えてみましょう。

もう一方の合成 `f ∘ g = id` も確認します。

```lean
example : TextII.affine ∘ TextII.affineInv = id := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
y から 1 を引いて 2 で割った値を一次写像に入れると、出力は y です。今回は終域の任意の点が戻ることを確かめました。

### Lean での証明

```lean
example : TextII.affine ∘ TextII.affineInv = id := by
  funext y
  change 2 * ((y - 1) / 2) + 1 = y
  ring
```

</details>

## 第13問　存在証明から証人を選ぶ

`Classical.choose h` は存在証明 h から対象を選びます。選んだ対象の性質は `Classical.choose_spec h` で得ます。選択は一般に計算アルゴリズムを与えません。

```lean
example {α : Type*} (P : α → Prop) (h : ∃ x, P x) : P (Classical.choose h) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
存在証明から選んだ元がもとの条件を満たすことは選択の仕様から従います。元を選ぶ操作と、その性質を使う操作を区別できます。

### Lean での証明

```lean
example {α : Type*} (P : α → Prop) (h : ∃ x, P x) : P (Classical.choose h) := by
  exact Classical.choose_spec h
```

</details>

## 第14問　全射から構成した写像は右逆写像

`inverseOfSurj f hs y` は全射性 `hs` が保証する入力から一つを選ぶ `noncomputable def` です。ここでは単射性は仮定しません。

```lean
example {α β : Type*} (f : α → β) (hs : Function.Surjective f) (y : β) : f (TextII.inverseOfSurj f hs y) = y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各 y について f x = y となる x を一つ選び、g y とします。選んだ条件そのものから f (g y) = y となり、g は右逆写像です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hs : Function.Surjective f) (y : β) : f (TextII.inverseOfSurj f hs y) = y := by
  unfold TextII.inverseOfSurj
  exact Classical.choose_spec (hs y)
```

</details>

## 第15問　単射性を使って左逆写像を得る

`g (f x) = x` は入力を取り戻す条件、`f (g y) = y` は目的の出力を実現する条件です。どちらから使えるか考えてみましょう。

全射性で選んだ入力が元の入力と一致することを、単射性を使って示します。

```lean
example {α β : Type*} (f : α → β) (hi : Function.Injective f) (hs : Function.Surjective f) (x : α) : TextII.inverseOfSurj f hs (f x) = x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
f (g (f x)) = f x が右逆性から従います。f が単射なら外側の f を消せるので、g (f x) = x も得られます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hi : Function.Injective f) (hs : Function.Surjective f) (x : α) : TextII.inverseOfSurj f hs (f x) = x := by
  apply hi
  exact TextII.inverseRight f hs (f x)
```

</details>

## 第16問　左逆写像があれば単射

左逆写像の条件は任意の x について g (f x) = x です。このゲームの `calc` を一手ずつの書き換えに直しています。

```lean
example {α β : Type*} {f : α → β} {g : β → α} (hl : Function.LeftInverse g f) : Function.Injective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
同じ出力に左逆写像を作用させれば、元の入力がそれぞれ復元されます。出力が等しいとき入力も等しいので単射です。

### Lean での証明

```lean
example {α β : Type*} {f : α → β} {g : β → α} (hl : Function.LeftInverse g f) : Function.Injective f := by
  intro a b hab
  have heq : g (f a) = g (f b) := congrArg g hab
  rw [hl a, hl b] at heq
  exact heq
```

</details>

## 第17問　右逆写像があれば全射

`g (f x) = x` は入力を取り戻す条件、`f (g y) = y` は目的の出力を実現する条件です。どちらから使えるか考えてみましょう。

右逆写像の条件は任意の y について f (g y) = y です。

```lean
example {α β : Type*} {f : α → β} {g : β → α} (hr : Function.RightInverse g f) : Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
右逆写像 g は任意の y に原像 g y を指定します。f (g y) = y をそのまま使えば全射性が従います。

### Lean での証明

```lean
example {α β : Type*} {f : α → β} {g : β → α} (hr : Function.RightInverse g f) : Function.Surjective f := by
  intro y
  refine ⟨g y, ?_⟩
  exact hr y
```

</details>

## 第18問　合成の等号から左逆写像の条件へ

`g (f x) = x` は入力を取り戻す条件、`f (g y) = y` は目的の出力を実現する条件です。どちらから使えるか考えてみましょう。

第13ワールドの `congrArg` を利用して、合成写像の等号を値の等号に変えます。

```lean
example {α β : Type*} {f : α → β} {g : β → α} (hl : g ∘ f = id) : Function.LeftInverse g f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
g ∘ f が恒等写像なら、任意の入力 x に両辺を作用させて g (f x) = x です。これが左逆の点ごとの条件です。

### Lean での証明

```lean
example {α β : Type*} {f : α → β} {g : β → α} (hl : g ∘ f = id) : Function.LeftInverse g f := by
  intro x
  exact congrArg (fun k : α → α => k x) hl
```

</details>

## 第19問　合成の等号から右逆写像の条件へ

`g (f x) = x` は入力を取り戻す条件、`f (g y) = y` は目的の出力を実現する条件です。どちらから使えるか考えてみましょう。

今度は終域上の合成写像を考えます。

```lean
example {α β : Type*} {f : α → β} {g : β → α} (hr : f ∘ g = id) : Function.RightInverse g f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
f ∘ g が終域上の恒等写像なら、終域の任意の y に対して f (g y) = y です。この順序で g は f の右逆になります。

### Lean での証明

```lean
example {α β : Type*} {f : α → β} {g : β → α} (hr : f ∘ g = id) : Function.RightInverse g f := by
  intro y
  exact congrArg (fun k : β → β => k y) hr
```

</details>

## 第20問　全単射と逆写像の存在

`g (f x) = x` は入力を取り戻す条件、`f (g y) = y` は目的の出力を実現する条件です。どちらから使えるか考えてみましょう。

補助定理を組み合わせて、全単射と逆写像の対応の両方向を証明します。

```lean
example {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∃ g : β → α, g ∘ f = id ∧ f ∘ g = id := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
全単射なら各出力にただ一つの原像があり、その原像を返す写像が両側の逆写像になります。逆に両側の逆写像があれば、左逆で入力を復元でき、右逆でどの出力にも原像を与えられます。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∃ g : β → α, g ∘ f = id ∧ f ∘ g = id := by
  constructor
  intro hf
  rcases hf with ⟨hi, hs⟩
  refine ⟨TextII.inverseOfSurj f hs, ?_, ?_⟩
  funext x
  exact TextII.inverseLeft f hi hs x
  funext y
  exact TextII.inverseRight f hs y
  intro h
  rcases h with ⟨g, hl, hr⟩
  have hleft : Function.LeftInverse g f := TextII.leftFromComp hl
  have hright : Function.RightInverse g f := TextII.rightFromComp hr
  constructor
  exact TextII.injectiveOfLeft hleft
  exact TextII.surjectiveOfRight hright
```

</details>

## 第21問　逆写像の一意性

左逆写像 g と右逆写像 h があれば、その二つは等しくなります。このゲームの合成による `calc` 証明と同じ推論を、点ごとの等式で行います。

```lean
example {α β : Type*} (f : α → β) (g h : β → α) (hg : g ∘ f = id) (hh : f ∘ h = id) : g = h := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
y を任意に取ります。一方の逆写像 h により y = f(h(y)) です。これを g に入れ、g が左逆であることを使えば g(y) = g(f(h(y))) = h(y) です。よって二つの逆写像は一致します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (g h : β → α) (hg : g ∘ f = id) (hh : f ∘ h = id) : g = h := by
  funext y
  have hl : Function.LeftInverse g f := TextII.leftFromComp hg
  have hr : Function.RightInverse h f := TextII.rightFromComp hh
  have heq : g (f (h y)) = h y := hl (h y)
  rw [hr y] at heq
  exact heq
```

</details>

## 第22問　片側逆写像の反例：左の合成

`Unit` は一元型、`Bool` は二元型です。`oneToTwo` は `false` を返し、`twoToOne` は () を返します。

```lean
example : TextII.twoToOne ∘ TextII.oneToTwo = id := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一元の型から出発して戻ると、戻り先の候補は一つしかありません。この向きの合成は必ず恒等写像です。

### Lean での証明

```lean
example : TextII.twoToOne ∘ TextII.oneToTwo = id := by
  funext x
  cases x
  rfl
```

</details>

## 第23問　片側逆写像の反例：右の合成は異なる

出力が重ならない写像でも、終域に届かない元があるかもしれません。反例にはそのような元が一つあれば十分です。

左側の合成は成立しましたが、右側の合成も成立するとは限りません。

```lean
example : TextII.oneToTwo ∘ TextII.twoToOne ≠ id := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二元の型から一元の型を通ると二つの入力が同じ値にまとめられます。実際に `true` が `false` に戻るため、この向きは恒等写像になりません。

### Lean での証明

```lean
example : TextII.oneToTwo ∘ TextII.twoToOne ≠ id := by
  intro h
  have hbad : false = true := congrArg (fun k : Bool → Bool => k true) h
  cases hbad
```

</details>

## 第24問　整数の二倍は単射

出力が重ならない写像でも、終域に届かない元があるかもしれません。反例にはそのような元が一つあれば十分です。

`doubleInt` は整数から整数への写像 n ↦ 2n です。

```lean
example : Function.Injective TextII.doubleInt := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
2a = 2b と仮定します。両辺を 2 で約せば a = b です。異なる二入力が同じ値に写ることはないため、この写像は単射です。

### Lean での証明

```lean
example : Function.Injective TextII.doubleInt := by
  intro a b hab
  change 2 * a = 2 * b at hab
  omega
```

</details>

## 第25問　整数の二倍は全射でない

出力が重ならない写像でも、終域に届かない元があるかもしれません。反例にはそのような元が一つあれば十分です。

同じ二倍の式でも、実数上と整数上では全射性が異なります。

```lean
example : ¬ Function.Surjective TextII.doubleInt := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
もし全射なら整数 1 に対応する整数 n があり、2n = 1 です。左辺は偶数、右辺は奇数なので矛盾します。単射であることだけでは全射性は従いません。

### Lean での証明

```lean
example : ¬ Function.Surjective TextII.doubleInt := by
  intro hf
  rcases hf 1 with ⟨n, hn⟩
  change 2 * n = 1 at hn
  omega
```

</details>

## 第26問　非負実数を終域とする平方写像の値

平方写像について定義域と終域を別々に変えます。負の出力を除くことと、符号だけ違う二つの入力を除くことの効果を比べます。

第13ワールドの `squareToNonneg` は終域だけを非負実数に変更した写像です。

```lean
example : TextII.squareToNonneg 1 = TextII.squareToNonneg (-1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
終域だけを非負実数に制限しても、1 と −1 は同じ値に写ります。出力に付く非負性の証明は二つの数値を区別しません。

### Lean での証明

```lean
example : TextII.squareToNonneg 1 = TextII.squareToNonneg (-1) := by
  apply Subtype.ext
  exact TextII.squareEqualValues
```

</details>

## 第27問　終域を変えても非単射

平方写像について定義域と終域を別々に変えます。負の出力を除くことと、符号だけ違う二つの入力を除くことの効果を比べます。

終域を非負実数に変更した平方写像について、単射性の否定を証明します。

```lean
example : ¬ Function.Injective TextII.squareToNonneg := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
1 と −1 を二乗した値はともに 1 です。非負であるという証明を添えても、値が同じなら部分型の元として一致します。よって終域だけを変えても単射にはなりません。

### Lean での証明

```lean
example : ¬ Function.Injective TextII.squareToNonneg := by
  intro hf
  have hbad : (1 : ℝ) = -1 := hf TextII.nonnegCodomainEqual
  norm_num at hbad
```

</details>

## 第28問　終域を変えると全射

平方写像について定義域と終域を別々に変えます。負の出力を除くことと、符号だけ違う二つの入力を除くことの効果を比べます。

終域の元 y は値 `y.val` と非負性 `y.property` を備えています。

```lean
example : Function.Surjective TextII.squareToNonneg := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
非負の実数 y を任意に取ります。√y を入力すれば、その平方は y です。非負の実数を表す部分型では値の一致から元の一致が従うため、全射です。

### Lean での証明

```lean
example : Function.Surjective TextII.squareToNonneg := by
  intro y
  refine ⟨Real.sqrt y.val, ?_⟩
  apply Subtype.ext
  exact Real.sq_sqrt y.property
```

</details>

## 第29問　補充：非負実数上の平方は単射

平方写像について定義域と終域を別々に変えます。負の出力を除くことと、符号だけ違う二つの入力を除くことの効果を比べます。

定義域と終域の両方を非負実数にした `squareOnNonneg` を考えます。

```lean
example : Function.Injective TextII.squareOnNonneg := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
非負の二数の平方が等しければ、両辺の非負の平方根から元の二数が等しいと分かります。定義域の制限で符号の曖昧さが消えました。

### Lean での証明

```lean
example : Function.Injective TextII.squareOnNonneg := by
  intro a b hab
  have hs : a.val ^ 2 = b.val ^ 2 := congrArg Subtype.val hab
  have hr := congrArg Real.sqrt hs
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hr
  apply Subtype.ext
  exact hr
```

</details>

## 第30問　補充：非負実数上の平方は全射

平方写像について定義域と終域を別々に変えます。負の出力を除くことと、符号だけ違う二つの入力を除くことの効果を比べます。

今度は入力も部分型です。平方根が非負である証明も必要です。

```lean
example : Function.Surjective TextII.squareOnNonneg := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
非負実数 y の非負の平方根は、制限後の定義域にも属します。その平方は y なので、すべての y に原像があります。

### Lean での証明

```lean
example : Function.Surjective TextII.squareOnNonneg := by
  intro y
  refine ⟨⟨Real.sqrt y.val, Real.sqrt_nonneg _⟩, ?_⟩
  apply Subtype.ext
  exact Real.sq_sqrt y.property
```

</details>

## 第31問　補充：非負実数上の平方は全単射

平方写像について定義域と終域を別々に変えます。負の出力を除くことと、符号だけ違う二つの入力を除くことの効果を比べます。

二つの性質を組み合わせて、非負実数上の平方写像が全単射であることを示します。

```lean
example : Function.Bijective TextII.squareOnNonneg := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
定義域と終域の両方を非負実数にそろえると、どの値にも非負の平方根がちょうど一つあります。これが平方写像の全単射性です。

### Lean での証明

```lean
example : Function.Bijective TextII.squareOnNonneg := by
  constructor
  exact TextII.squareOnNonnegInjective
  exact TextII.squareOnNonnegSurjective
```

</details>

## 第32問　総仕上げ：平方写像の逆写像の存在

平方写像について定義域と終域を別々に変えます。負の出力を除くことと、符号だけ違う二つの入力を除くことの効果を比べます。

非負実数上の平方写像について、全単射と逆写像の対応を再利用します。

```lean
example : ∃ g : TextII.NonnegReal → TextII.NonnegReal, g ∘ TextII.squareOnNonneg = id ∧ TextII.squareOnNonneg ∘ g = id := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
非負実数上の平方写像は全単射なので両側の逆写像が存在します。それが各非負実数にその非負の平方根を対応させる写像です。

### Lean での証明

```lean
example : ∃ g : TextII.NonnegReal → TextII.NonnegReal, g ∘ TextII.squareOnNonneg = id ∧ TextII.squareOnNonneg ∘ g = id := by
  apply (TextII.bijectiveIffInverse TextII.squareOnNonneg).mp
  exact TextII.squareOnNonnegBijective
```

</details>
