# 第14回　単射・全射・全単射

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全32問。出力を一つ決めたとき、対応する入力は何個あるでしょうか。一次写像と平方写像を調べ、片側だけ元に戻せる写像と両側から元に戻せる写像を比べます。

第10・15・25・31問には紙の課題があります。課題の解答例と Lean の模範解答は別々に開けます。[通常の Lean で試す補助教材](../Test/World14Supplement.lean) には、紙の課題の検算と、具体的な逆写像を使う証明もあります。

## 第1問　単射の定義を読む

第13回の最後に、異なる入力が同じ値に写る例を見ました。出力が等しければ入力も等しいとき、写像は**単射**です。`Function.Injective f` の定義では二つの入力は暗黙の引数です。`intro` で名前を付け、仮定 h に入力と等式を渡してみましょう。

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

実数を 2 倍して 1 を足す写像 `TextII.affine` で、違う入力が同じ出力になるでしょうか。二つの出力を等しいと置き、入力の間にどんな関係があるか調べます。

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

今度は終域の側から考えます。どの y に対しても `f x = y` となる入力 x が少なくとも一つあれば、f は**全射**です。`Function.Surjective f` を示すとき、最初に受け取るのは x と y のどちらでしょうか。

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

第2問で単射と分かった一次写像に、出力として好きな実数 y を注文できますか。`2 * x + 1 = y` を満たす入力を y を使って表してみましょう。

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

第13回の `Set.range f` は、実際に出力できる値の集合でした。第3問の条件を、像と終域全体 `Set.univ` の関係としてどう表せるでしょうか。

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
  ext y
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

二乗した値から、元の実数の符号まで分かるでしょうか。ゴールの二つの入力について、`TextII.squareMap` の値を比べてみましょう。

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

第6問の等式は、単射性を否定するのにどう使えるでしょうか。もし単射なら、等しい出力から入力について何が言えるか考えます。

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
  have hbad := hf TextII.squareEqualValues
  norm_num at hbad
```

</details>

## 第8問　平方写像は全射でない

第7問では同じ値に写る入力が複数ありました。今度は逆に、実数をいくら探しても二乗して得られない値があるか調べましょう。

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

第2問と第4問の結果を合わせると、`2 * x + 1 = y` の解の個数はいくつでしょうか。単射と全射の両方を満たす写像を**全単射**と呼び、Lean では `Function.Bijective` と書きます。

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

第4回で学んだ量化の順序に注意し、第9問の観察を一般の写像で確かめます。`∀ y, ∃! x, f x = y` の `∃!` は「ただ一つ存在する」です。全単射のどちらの条件が存在を、どちらが一意性を保証するでしょうか。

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

### 紙で考える課題


`{1, 2, 3}` から `{a, b}` への写像で、全射の例と、単射でも全射でもない例を一つずつ作りましょう。単射も作れるでしょうか。各出力に対応する入力の個数で説明してください。向きを逆にするとどうでしょうか。

<details>
<summary>紙の課題の解答例を開く</summary>

例えば、次のように値を割り当てます。a と b は異なるものとします。

| 写像 | 1 の行き先 | 2 の行き先 | 3 の行き先 | a に届く入力の個数 | b に届く入力の個数 |
| --- | --- | --- | --- | --- | --- |
| f | a | a | b | 2 | 1 |
| g | a | a | a | 3 | 0 |

f は両方に届くので全射です。g は b に届かず、異なる入力が同じ値に写るので、単射でも全射でもありません。

単射なら a と b に届く入力はそれぞれ高々一つで、合計しても 2 個です。入力は 3 個あるので、そのような単射は作れません。向きを逆にすれば `a ↦ 1`、`b ↦ 2` が単射です。ただし、入力が 2 個しかないので 3 個の出力すべてに届く全射は作れません。

</details>

## 第11問　一次写像の逆：左から合成

第4問で出力から入力を求めた手順を写像 `TextII.affineInv` として使います。まず `TextII.affine` を作用させ、次にその操作を逆順に取り消すと、どの入力も元に戻るでしょうか。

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

第11問と合成の順を入れ替えます。今度は終域の値 y から出発し、入力を求めてから一次写像を作用させます。どの y に対しても元に戻るでしょうか。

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

第4問では方程式を解いて入力を式で書けました。存在証明 `h : ∃ x, P x` だけが手元にあるときはどうでしょうか。ここでは**選択公理**を使います。`Classical.choose h` は条件を満たす元を一つ指し、候補が複数あるときにどれを選ぶかは一般には分かりません。`Classical.choose_spec h` は、その元が条件を満たす証明です。

```lean
example {α : Type*} (P : α → Prop) (h : ∃ x, P x) : P (Classical.choose h) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Classical.choose h` が与えるのは元であり、`Classical.choose_spec h` が与えるのはその元についての証明です。選択公理を使えば存在から元を一つ選べますが、一般にその元を計算する手順が得られるわけではありません。

### Lean での証明

```lean
example {α : Type*} (P : α → Prop) (h : ∃ x, P x) : P (Classical.choose h) := by
  exact Classical.choose_spec h
```

</details>

## 第14問　全射から構成した写像は右逆写像

全射の証明 `hs` に出力 y を渡すと、`hs y : ∃ x, f x = y` が得られます。第13問の操作で各 y に入力を一つずつ割り当てた写像が `TextII.inverseOfSurj f hs` です。選んだ入力を f に戻すとどうなりますか。

```lean
example {α β : Type*} (f : α → β) (hs : Function.Surjective f) (y : β) : f (TextII.inverseOfSurj f hs y) = y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各 y に対して `f x = y` を満たす x を一つ選び、`g y` とします。選んだ条件がそのまま `f (g y) = y` を与えます。任意の全射からこのように右逆写像を作れるという一般の主張には、選択公理が必要です。第11・12問のように式を指定できれば、個々の入力を選ぶ必要はありません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hs : Function.Surjective f) (y : β) : f (TextII.inverseOfSurj f hs y) = y := by
  unfold TextII.inverseOfSurj
  exact Classical.choose_spec (hs y)
```

</details>

## 第15問　単射性を使って左逆写像を得る

第14問の写像を g とします。`g (f x)` は、x と同じ出力を与える入力の一つです。f が単射なら、これが必ず x 自身になるのはなぜでしょうか。

```lean
example {α β : Type*} (f : α → β) (hi : Function.Injective f) (hs : Function.Surjective f) (x : α) : TextII.inverseOfSurj f hs (f x) = x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第14問の右逆の等式に `f x` を入れると `f (g (f x)) = f x` です。単射性から `g (f x) = x` が従います。選択公理で作った g を使いましたが、単射なら各出力に対応する入力は一つに決まります。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hi : Function.Injective f) (hs : Function.Surjective f) (x : α) : TextII.inverseOfSurj f hs (f x) = x := by
  apply hi
  exact TextII.inverseRight f hs (f x)
```

</details>

### 紙で考える課題


二つの値を持つ `Bool` から一つの値だけを持つ `Unit` への写像 f を考えます。全射ですが単射ではないのはなぜですか。`TextII.inverseOfSurj` がどちらの入力を選んでも、右逆にはなり、左逆にはならないことを説明しましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

`f false = f true = ()` です。終域にある唯一の値には入力がありますが、二つの異なる入力からその値に届くので単射ではありません。

全射性の証明を `hs` とし、`g = TextII.inverseOfSurj f hs` とします。`g ()` がどちらの値でも `f (g ()) = ()` です。したがって g は右逆写像です。

左逆写像なら `g (f false) = false` かつ `g (f true) = true` です。すると同じ `g ()` が二つの異なる値に等しくなるので、左逆写像にはなれません。どちらが選ばれたのかを特定せずに結論が出ます。

</details>

## 第16問　左逆写像があれば単射

今度は逆に、`∀ x, g (f x) = x` を仮定します。これが `Function.LeftInverse g f`、つまり g が f の左逆写像であるという条件です。二つの出力が等しいとき、両辺に g を作用させて何を取り戻せますか。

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

第16問と合成の順を入れ替えた `∀ y, f (g y) = y` が `Function.RightInverse g f` です。g が f の右逆写像なら、指定された出力 y に届く入力をどう見つけられますか。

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

第11問のような写像の等式 `g ∘ f = id` から、第16問の点ごとの条件を取り出せますか。第13回第16問の `congrFun` で両辺を同じ入力に適用します。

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
  exact congrFun hl x
```

</details>

## 第19問　合成の等号から右逆写像の条件へ

第18問では定義域の元に注目しました。`f ∘ g = id` から第17問の条件を得るには、どちらの型の元に両辺を適用すればよいでしょうか。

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
  exact congrFun hr y
```

</details>

## 第20問　全単射と逆写像の存在

第14・15問で作った一つの写像が、二つの合成の条件を同時に満たすことを確かめましょう。逆に、そのような写像が与えられたら、第16〜19問のどの結果から単射性と全射性が戻りますか。

```lean
example {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∃ g : β → α, g ∘ f = id ∧ f ∘ g = id := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
全単射なら、第14問で選択公理を使って作った右逆写像が、第15問により左逆写像にもなります。各点での等式から写像の外延性で合成の等式が得られます。逆に、両側の逆写像が与えられれば、左逆の条件から単射性、右逆の条件から全射性が従います。この向きでは新たに入力を選ぶ必要はありません。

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

f の左逆写像 g と右逆写像 h が別々に与えられました。両者は違う写像になり得るでしょうか。任意の y に対して `g (f (h y))` を内側と外側のどちらからでも簡単にできることに注目します。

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

第21問で左右両方の条件がそろうことには意味がありました。元が `()` 一つの `Unit` と二つの値を持つ `Bool` を使って、片方だけ成り立つ例を調べます。`TextII.oneToTwo` で `Bool` に行き、`TextII.twoToOne` で `Unit` に戻るとどうなりますか。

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

第22問と同じ二つの写像で、今度は `Bool` から出発します。途中で `Unit` を通ると、元の二つの値を区別して復元できるでしょうか。恒等写像と違う値になる入力を探しましょう。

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
  have hbad : false = true := congrFun h true
  cases hbad
```

</details>

## 第24問　整数の二倍は単射

実数で調べた一次写像を思い出し、整数を 2 倍する `TextII.doubleInt` を考えます。二つの整数を 2 倍して等しくなったら、元の整数も等しいでしょうか。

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

第24問では出力から元の整数を区別できました。では、どの整数も出力として実現できますか。方程式 `2 * n = y` が整数解を持つ条件を考えます。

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

### 紙で考える課題


整数から整数、実数から実数、整数から偶数全体への三つの写像を、どれも「2 倍する」と定めます。それぞれの単射性と全射性を表にし、理由も書いてください。

<details>
<summary>紙の課題の解答例を開く</summary>

| 定義域 | 終域 | 単射 | 全射 | 出力 y に対応する入力 |
| --- | --- | --- | --- | --- |
| ℤ | ℤ | ○ | × | 偶数なら y / 2、奇数なら存在しません |
| ℝ | ℝ | ○ | ○ | y / 2 は常に実数です |
| ℤ | 偶数全体 | ○ | ○ | y = 2k と書けば、整数 k が入力です |

どの場合も 2x = 2x′ なら 2 で約して x = x′ となるので単射です。1 行目と 3 行目では、実際に出力される整数は同じです。終域に奇数が含まれるかどうかで全射性が変わります。

</details>

## 第26問　非負実数を終域とする平方写像の値

第13回で作った `TextII.squareToNonneg` は、入力を実数のままにして終域だけを非負実数に替えた平方写像です。第6問の等式は、出力に非負性の証明が付いても成り立つでしょうか。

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

第26問の二つの入力は、終域を狭めた後も区別できるでしょうか。第7問で単射性を否定したときの論法を使ってみましょう。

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
  have hbad := hf TextII.nonnegCodomainEqual
  norm_num at hbad
```

</details>

## 第28問　終域を変えると全射

第8問の反例は、新しい終域の元でしょうか。今度は `y : TextII.NonnegReal` が指定されます。`y.val` が表す値と `y.property` が保証する条件を区別して、対応する入力を探しましょう。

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

## 第29問　非負実数上の平方は単射

第27問で残った問題を解消するため、入力も非負実数に限った `TextII.squareOnNonneg` を調べます。二つの平方が等しいとき、入力の非負性をどこで使えば元の値の等しさを示せるでしょうか。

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

## 第30問　非負実数上の平方は全射

第28問で見つけた入力は、定義域を非負実数に狭めた後も使えますか。今度は入力の値と、それが新しい定義域に入る証明の両方が必要です。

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

## 第31問　非負実数上の平方は全単射

第29・30問を合わせると、非負実数を一つ決めたとき、それを二乗の結果として与える非負実数は何個あるでしょうか。第9問と同じように二つの性質をまとめます。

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

### 紙で考える課題


平方写像の定義域と終域をそれぞれ ℝ または [0, ∞) にした四通りについて、単射か、全射かを表にしてください。入力を制限すると何が変わり、出力の行き先を制限すると何が変わるでしょうか。

<details>
<summary>紙の課題の解答例を開く</summary>

| 定義域 | 終域 | 単射 | 全射 |
| --- | --- | --- | --- |
| ℝ | ℝ | × | × |
| ℝ | [0, ∞) | × | ○ |
| [0, ∞) | ℝ | ○ | × |
| [0, ∞) | [0, ∞) | ○ | ○ |

入力に負の数も許すと 1 と −1 がどちらも 1 に写ります。入力を非負に限ると、二乗の値が等しければ両辺の非負の平方根を取ることで元の値が一致します。

どちらの定義域でも負の値は出力できません。一方、任意の y ≥ 0 に対して √y はどちらの定義域にも入り、二乗すると y です。したがって像は常に [0, ∞) で、終域をこの集合にしたときだけ全射になります。

</details>

## 第32問　総仕上げ：平方写像の逆写像の存在

第31問の全単射性から、二乗を両側から取り消す写像の存在が分かりますか。第20問の同値のどちらの向きを使うか考えてください。

```lean
example : ∃ g : TextII.NonnegReal → TextII.NonnegReal, g ∘ TextII.squareOnNonneg = id ∧ TextII.squareOnNonneg ∘ g = id := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
今回は `TextII.bijectiveIffInverse` の順方向を使ったため、第14問の選択公理による構成を経由しています。一方、非負実数 y を非負の平方根 √y に送る写像を具体的に指定することもできます。二乗してから平方根を取っても、その逆でも元に戻るので、この方法なら原像を選択公理で選ぶ必要はありません。

### Lean での証明

```lean
example : ∃ g : TextII.NonnegReal → TextII.NonnegReal, g ∘ TextII.squareOnNonneg = id ∧ TextII.squareOnNonneg ∘ g = id := by
  apply (TextII.bijectiveIffInverse TextII.squareOnNonneg).mp
  exact TextII.squareOnNonnegBijective
```

### 第14回のまとめ

#### 出力から入力を数える
終域の各 y に対し、`f x = y` となる x が高々一つなら単射、少なくとも一つなら全射、ちょうど一つなら全単射です。整数を 2 倍する写像は単射ですが、奇数が像に入らないため、終域を整数全体とすると全射ではありません。

#### どちらから元に戻すか
`g ∘ f = id` なら g で入力を復元できるので f は単射です。`f ∘ g = id` ならどの y にも入力 `g y` があるので f は全射です。`Unit` と `Bool` の例では一方しか成り立ちませんでした。左逆と右逆が両方あれば二つは一致し、全単射の逆写像はただ一つに決まります。

#### 平方写像の定義域と終域
実数全体から実数全体への平方写像は、符号の異なる入力が同じ値に写り、負の値には届きません。定義域だけを非負実数にすると単射だけが、終域だけを非負実数にすると全射だけが成り立ちます。両方を非負実数にすれば全単射です。

#### 選択公理を使ったところ
第13・14問では `Classical.choose` で各出力に入力を一つずつ選び、全射から右逆写像を作りました。第15問と第20問の順方向、第32問もこの構成を使っています。一次写像では `y ↦ (y − 1) / 2`、非負実数上の平方写像では `y ↦ √y` と具体的に逆写像を指定できるので、原像を選ぶために選択公理を使わずに済みます。

#### 次に学べる二つの回

- 第12回「順序関係」も終えたら、[第15回「像と逆像」](world15.md) で、集合を写して元に戻すときに単射性や全射性がどう働くかを調べます。
- 第11回「同値関係と商集合」も終えたら、[第16回「写像の合成と商集合」](world16.md) で、同じ値を取る入力をまとめると全単射を作れる理由を考えます。

</details>
