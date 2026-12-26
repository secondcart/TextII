# 第21回　Cantorの定理

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全33問。ある型の元を行番号にして、その部分集合を一行に一つずつ書きます。どんな書き方をしても、表に載らない部分集合があるのはなぜでしょうか。

[第18回](world18.md) の濃度の比較が出発点です。第8・28・33問には紙の課題があります。紙の解答例と Lean の模範解答は別々に開けます。[補助教材](../Test/World21Supplement.lean) では、三つの課題の証明と、排中律や選択公理を使う箇所を確認できます。

Lean で各例を試すときは、ファイルの冒頭に次の三行を置いてください。`cantorU` は第21問で使う宇宙レベルの名前です。

```lean
import Game.Topics.CantorTheorem
open Set
universe cantorU
```

## 第1問　冪集合への所属条件

`A = {1, 2}` のとき、`{1}` は `A` の冪集合に入りますか。どの集合の元を調べればよいでしょうか。

`Set α` は型 `α` の元から作る部分集合すべての型です。`A : Set α` を一つ指定すると、その部分集合全体が `Set.powerset A`、画面での `𝒫 A` です。

```lean
example {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`B ∈ 𝒫 A` を一段ほどくと `B ⊆ A` になります。例えば `{1}` の唯一の元 1 は `{1, 2}` に入るので、`{1}` はこの集合の冪集合の元です。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  rfl
```

</details>

## 第2問　集合は自身の冪集合に属する

第1問の `B` に `A` 自身を入れると、どんな包含関係になりますか。

`A ∈ 𝒫 A` で右辺の元になるのは集合です。`x ∈ A` で左辺に置く元との違いに注意しましょう。

```lean
example {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x ∈ A` なら当然 `x ∈ A` です。これで `A ⊆ A` が分かり、`A ∈ 𝒫 A` が従います。空集合も自身の部分集合です。

### Lean での証明

```lean
example {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  intro x hx
  exact hx
```

</details>

## 第3問　対角集合への所属条件

`f : α → Set α` を表にして、行 `a` と列 `x` の交点に「`x ∈ f a` か」を書きます。行と列が同じ `a` の位置には、どんな命題が来ますか。

その位置の答えを各行で反転し、所属する側になった元を集めた集合を `D = TextII.cantorDiagonal f` と呼びます。

```lean
example {α : Type*} (f : α → Set α) (a : α) : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対角成分は `a ∈ f a` です。これを反転した `a ∉ f a` が、ちょうど `a ∈ D` の条件です。所属を否定するだけで集合を定義でき、各成分の真偽をあらかじめ判定する必要はありません。

### Lean での証明

```lean
example {α : Type*} (f : α → Set α) (a : α) : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := by
  rfl
```

</details>

## 第4問　同値の順方向から否定を得る

もし `P ↔ ¬ P` が成り立つとしたら、`P` の証明を同値の順方向に渡すと何が起こりますか。

まず `¬ P` を示します。ここでは同値の逆方向を使わずに進められます。

```lean
example (P : Prop) (h : P ↔ ¬ P) : ¬ P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`hp : P` を受け取ると、`h.mp hp` は `¬ P` を証明します。そこへ `hp` を渡せば矛盾です。こうして `P → False`、つまり `¬ P` が得られます。排中律は使いません。

### Lean での証明

```lean
example (P : Prop) (h : P ↔ ¬ P) : ¬ P := by
  intro hp
  have hn : ¬ P := h.mp hp
  exact hn hp
```

</details>

## 第5問　命題とその否定は同値にならない

第4問で得た `¬ P` を、まだ使っていない同値の逆方向に渡すと、何が戻ってきますか。

```lean
example (P : Prop) : ¬ (P ↔ ¬ P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`P ↔ ¬ P` を仮定します。`P` が成り立つと順方向から `¬ P` も得られて矛盾するので、`¬ P` が分かります。今度は逆方向から `P` が従い、得られたばかりの `¬ P` と矛盾します。`P` の真偽で場合分けしていないので、排中律は不要です。

### Lean での証明

```lean
example (P : Prop) : ¬ (P ↔ ¬ P) := by
  intro h
  have hn : ¬ P := TextII.cantorNegOfIff P h
  have hp : P := h.mpr hn
  exact hn hp
```

</details>

## 第6問　対角集合はどの行とも異なる

第3問の対角集合 `D` が行 `f a` と一致すると仮定します。列 `a` で両者の所属条件を比べると、第5問の `P` にはどんな命題が入りますか。

```lean
example {α : Type*} (f : α → Set α) (a : α) : TextII.cantorDiagonal f ≠ f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`D = f a` を使うと `a ∈ D ↔ a ∉ f a` は `a ∈ D ↔ a ∉ D` になります。第5問でこの同値を否定できるので、どんな `a` に対しても `D ≠ f a` です。

### Lean での証明

```lean
example {α : Type*} (f : α → Set α) (a : α) : TextII.cantorDiagonal f ≠ f a := by
  intro h
  have hi : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := TextII.cantorMemDiagonal f a
  rw [← h] at hi
  exact TextII.cantorNotIffNot (a ∈ TextII.cantorDiagonal f) hi
```

</details>

## 第7問　対角集合は写像の値域に入らない

第6問では一行ずつ違いを示しました。これを「表のどこにもこの集合がない」と、値域 `Set.range f` を使ってどう言い表せますか。

値域の元は部分集合です。`D ∈ Set.range f` は、ある入力 `a` で `f a = D` になるという意味です。

```lean
example {α : Type*} (f : α → Set α) : TextII.cantorDiagonal f ∉ Set.range f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`D` が値域に入れば、それを出力する `a` が存在します。しかし第6問より `D ≠ f a` です。等式 `f a = D` の向きを入れ替えると、この不一致に直接反します。

### Lean での証明

```lean
example {α : Type*} (f : α → Set α) : TextII.cantorDiagonal f ∉ Set.range f := by
  intro h
  rcases h with ⟨a, ha⟩
  exact TextII.cantorDiagonalNe f a ha.symm
```

</details>

## 第8問　冪集合への全射は存在しない

第7問で見つけた「必ず漏れる集合」に、全射の定義を使うとどうなるでしょうか。

`α` が有限でも無限でも、元が一つもなくても同じ議論ができます。第4〜7問と同じく、排中律も仮定しません。

```lean
example {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`f : α → Set α` が全射なら、対角集合 `D` にも `f d = D` を満たす原像 `d` が存在します。対角集合の定義に代入すると `d ∈ D ↔ d ∉ D` となり、第5問に反します。原像は全射の仮定から取り出せるので、`α` の非空性も選択公理も要りません。

### Lean での証明

```lean
example {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  intro hf
  rcases hf (TextII.cantorDiagonal f) with ⟨d, hd⟩
  exact TextII.cantorDiagonalNe f d hd.symm
```

### 途中結果に名前を付ける場合

全射性 `hf` を対角集合に適用すると、その原像が存在すると分かります。これを `hpre` と名付けます。`rcases` で原像 `d` と等式 `hd` を取り出したら、最後に等式の向きを確かめましょう。

上の証明の `rcases` の一行を、次の二行に置き換えられます。

```lean
have hpre := hf (TextII.cantorDiagonal f)
rcases hpre with ⟨d, hd⟩
```

</details>

### 紙で考える課題

自然数を 0 から並べ、`f(n) = {m : ℕ | m > n}` とします。最初の三行を書き、対角集合 `D` を求めてください。どんな行番号 `n` に対しても `D ≠ f(n)` になる理由を、列 `n` の所属だけで説明しましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

**最初の三行を見てみます。**

| 行番号 `n` | `f(n)` | `n` 自身はこの行に入るか |
| ---: | --- | --- |
| 0 | `{1, 2, 3, …}` | 入りません |
| 1 | `{2, 3, 4, …}` | 入りません |
| 2 | `{3, 4, 5, …}` | 入りません |

どの行でも、対角の位置が「入る」ためには $n>n$ が必要です。これは成り立たないので、反転後はすべての行番号が入ります。

$$
D=\{n\in\mathbb N\mid n\notin f(n)\}=\mathbb N.
$$

図では所属を 1、非所属を 0 で表します。左の表の青い対角成分と、右の緑の列を見比べてください。

![行と列を 0 から 4 まで表示した所属表。対角成分の 0 を反転すると、どの行でも 1 になります。](world21-diagonal.svg)

**一つの行と比べます。** 例えば行 2 と違うことは、$2\in D$ かつ $2\notin f(2)$ だけで分かります。一般にも、任意の $n$ について $n\in D$ かつ $n\notin f(n)$ なので、$D\ne f(n)$ です。違いを示す列番号には、そのつど行番号と同じ $n$ を使えます。

</details>

## 第9問　一点集合に元が入ることを確かめる

第8問で全射がないと分かりました。では、異なる入力を区別したまま、各元を部分集合に送れるでしょうか。

候補は `a` を一点集合 `{a}` に送る `TextII.cantorSingleton` です。まず、元を後で取り出す手がかりになる所属を示します。

```lean
example {α : Type*} (a : α) : a ∈ TextII.cantorSingleton a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`a ∈ {a}` は `a = a` と同値です。二つの一点集合が同じだと仮定すると、この所属をもう一方へ移せます。

### Lean での証明

```lean
example {α : Type*} (a : α) : a ∈ TextII.cantorSingleton a := by
  exact Set.mem_singleton_iff.mpr rfl
```

</details>

## 第10問　一点集合に送る写像は単射

二つの一点集合 `{a}` と `{b}` が一致するとします。第9問で得た所属を使って、`a` と `b` をどう比べられますか。

```lean
example {α : Type*} : Function.Injective (TextII.cantorSingleton (α := α)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`a ∈ {a}` と `{a} = {b}` から `a ∈ {b}` が従います。後者は `a = b` と同値です。したがって一点集合に送る写像は単射です。

### Lean での証明

```lean
example {α : Type*} : Function.Injective (TextII.cantorSingleton (α := α)) := by
  intro a b h
  have ha : a ∈ TextII.cantorSingleton a := TextII.cantorSingletonMem a
  rw [h] at ha
  exact Set.mem_singleton_iff.mp ha
```

</details>

## 第11問　一点集合への埋め込みで濃度を比べる

第10問の単射を、第18回で使った濃度の不等式に読み替えられますか。

`α ↪ Set α` は写像と単射性の証明をまとめた型です。`TextII.cantorSingletonEmbedding α` がその一例です。

```lean
example (α : Type*) : TextII.SizeLE α (Set α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`TextII.SizeLE α (Set α)` は埋め込みが少なくとも一つ存在するという主張です。一点集合への写像でこれを示せるので、`α` の濃度は `Set α` の濃度以下です。

### Lean での証明

```lean
example (α : Type*) : TextII.SizeLE α (Set α) := by
  exact ⟨TextII.cantorSingletonEmbedding α⟩
```

</details>

## 第12問　冪集合との全単射は存在しない

第11問の不等式で、等号が成り立つ可能性を調べます。全単射があるとしたら、どの性質が第8問と両立しませんか。

```lean
example (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`e : α ≃ Set α` はどの部分集合にも届くので、`e.surjective` が得られます。第8問はこの全射性を否定します。したがって二つの型は同じ濃度になりません。

### Lean での証明

```lean
example (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoSurj e e.surjective
```

</details>

## 第13問　Cantor の定理

第11問の単射と第12問の全単射の不存在は、`TextII.SizeLT` のどの条件に対応しますか。

第18回で定義した濃度の狭義不等式を、ここで一つの定理にまとめます。

```lean
example (α : Type*) : TextII.SizeLT α (Set α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各元 `a` を `{a}` に送る写像は単射なので、元の型の濃度は冪集合の濃度以下です。一方、対角集合はどの行とも異なるため、冪集合への全射は存在しません。全単射も存在しないので、冪集合の濃度のほうが真に大きいと分かります。

### Lean での証明

```lean
example (α : Type*) : TextII.SizeLT α (Set α) := by
  constructor
  exact TextII.cantorSizeLE α
  exact TextII.cantorNoEquiv α
```

</details>

## 第14問　空の型の冪集合には元がある

`Empty` は元を一つも持たない型です。そこから部分集合を一つ作るには、まず `Empty` の元を選ぶ必要があるでしょうか。

`Empty` と、その部分集合全体を表す型 `Set Empty` を区別しましょう。

```lean
example : Nonempty (Set Empty) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
何も含めないという決め方で `∅ : Set Empty` が得られます。これは `Set Empty` の元を一つ与えるので、`Nonempty (Set Empty)` が成り立ちます。

### Lean での証明

```lean
example : Nonempty (Set Empty) := by
  exact ⟨(∅ : Set Empty)⟩
```

</details>

## 第15問　空の型の部分集合は空集合だけ

第14問で `Set Empty` の元を一つ見つけました。もう一つ、所属の仕方が違う部分集合を作れるでしょうか。

集合の外延性で導入する `x` の型に注目してください。

```lean
example (S : Set Empty) : S = ∅ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの部分集合に違いがあれば、どちらか一方にだけ属する `x : Empty` が必要です。`Empty` にはそのような元が一つもないので、すべての部分集合が `∅` に一致します。

### Lean での証明

```lean
example (S : Set Empty) : S = ∅ := by
  ext x
  cases x
```

</details>

## 第16問　空の型にも Cantor の定理が成り立つ

第14・15問を合わせると、`Empty` と `Set Empty` の要素数はそれぞれいくつですか。

今度は第13問の定理を使い、仮定に型の非空性が含まれていなかったことを確かめましょう。

```lean
example : TextII.SizeLT Empty (Set Empty) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`Empty` から `Set Empty` へは入力のない写像があり、これは単射です。ところが `∅ : Set Empty` に写る入力は一つもないので、全射はありません。濃度の比較は、この場合は 0 と 1 の比較です。

### Lean での証明

```lean
example : TextII.SizeLT Empty (Set Empty) := by
  exact TextII.cantorStrict Empty
```

</details>

## 第17問　三元集合の表から対角集合を求める

三つの行番号のうち、自分の行に入らないものはどれでしょうか。まず各行で、行番号と同じ名前を探してください。

| 行番号 | 行に書かれた集合 |
| --- | --- |
| `one` | `{one, two}` |
| `two` | `∅` |
| `three` | `{one, three}` |

Lean では行番号の型を `TextII.CantorThree`、表を `TextII.cantorThreeMap` と書きます。

```lean
example : TextII.cantorDiagonal TextII.cantorThreeMap = ({TextII.CantorThree.two} : Set TextII.CantorThree) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`one` は最初の行に、`three` は最後の行に入っています。中央の行は空なので `two` はそこに入りません。したがって対角集合は `{two}` です。入力の `one` などは三つの値に付けた名前です。

### Lean での証明

```lean
example : TextII.cantorDiagonal TextII.cantorThreeMap = ({TextII.CantorThree.two} : Set TextII.CantorThree) := by
  ext x
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorThreeMap]
```

</details>

## 第18問　三元集合の対角集合はどの行とも異なる

第17問の表を書き換えても、対角集合が表に現れないという結論は変わるでしょうか。

今度は行番号 `x` を固定したまま、表の大きさに依存しない理由を探してください。

```lean
example (x : TextII.CantorThree) : TextII.cantorDiagonal TextII.cantorThreeMap ≠ TextII.cantorThreeMap x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x` の行が `x` を含む条件と、対角集合が `x` を含む条件は互いに否定の関係です。どの表にも当てはまる第6問を使えば、三行を個別に計算する必要はありません。

### Lean での証明

```lean
example (x : TextII.CantorThree) : TextII.cantorDiagonal TextII.cantorThreeMap ≠ TextII.cantorThreeMap x := by
  exact TextII.cantorDiagonalNe TextII.cantorThreeMap x
```

</details>

## 第19問　冪集合をもう一度取ると濃度は増える

一つの部分集合を一つの元と見たら、第13問の対角線論法をもう一度使えるでしょうか。

`Set (Set α)` の元は、`α` の部分集合を集めた族です。

```lean
example (α : Type*) : TextII.SizeLT (Set α) (Set (Set α)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Set α` も一つの型なので、これを第13問の出発点にできます。すべての部分集合を並べるよりも、部分集合の族をすべて並べるほうが大きな濃度を要します。

### Lean での証明

```lean
example (α : Type*) : TextII.SizeLT (Set α) (Set (Set α)) := by
  exact TextII.cantorStrict (Set α)
```

</details>

## 第20問　冪集合の階層をさらに進める

第19問の右辺を次の出発点にすると、今度は何を一つの元として扱いますか。

`Set` の内側から順に、元、部分集合、部分集合の族と読みましょう。

```lean
example (α : Type*) : TextII.SizeLT (Set (Set α)) (Set (Set (Set α))) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
今度は部分集合の族を一つの元として、その族を集めた集合を考えました。第13問の定理は出発点の型を選ばないので、何回繰り返しても次の段階で濃度が真に増えます。

### Lean での証明

```lean
example (α : Type*) : TextII.SizeLT (Set (Set α)) (Set (Set (Set α))) := by
  exact TextII.cantorStrict (Set (Set α))
```

</details>

## 第21問　同じ宇宙レベルでも濃度に最大はない

冪集合を取るたびに濃度が増えるとしたら、Lean の宇宙レベルも一段ずつ上がるのでしょうか。

`α : Type cantorU` なら、部分集合を述語で表す `Set α` も `Type cantorU` に属します。ゴールで `α` と `β` の宇宙レベルが同じことに注目してください。

```lean
example (α : Type cantorU) : ∃ β : Type cantorU, TextII.SizeLT α β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どんな `α` を最大の候補としても、`β = Set α` が同じ宇宙レベルにあり、`α` より真に大きな濃度を持ちます。宇宙レベルが同じでも、元どうしの全単射があるとは限りません。

### Lean での証明

```lean
example (α : Type cantorU) : ∃ β : Type cantorU, TextII.SizeLT α β := by
  exact ⟨Set α, TextII.cantorStrict α⟩
```

</details>

## 第22問　Bool から冪集合への単射

`Bool` の二つの入力をそれぞれ一点集合に送ったとき、出力を見れば元の入力を区別できますか。

第10問では入力の型が何であってもよい形で、この問題を扱いました。

```lean
example : Function.Injective (TextII.cantorSingleton (α := Bool)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`false` と `true` はそれぞれ `{false}` と `{true}` に写ります。二つの一点集合が等しければ、一方の唯一の元は他方にも属するので、入力が一致します。よってこの写像は単射です。

### Lean での証明

```lean
example : Function.Injective (TextII.cantorSingleton (α := Bool)) := by
  exact TextII.cantorSingletonInj
```

</details>

## 第23問　Cantor の定理で Bool と冪集合の全単射を否定する

第22問の単射を別の写像に取り替えれば、`Bool` と `Set Bool` を一対一に対応させられるでしょうか。

まず、部分集合の数を計算せずに答えを出しましょう。

```lean
example : ¬ Nonempty (Bool ≃ Set Bool) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
どの `f : Bool → Set Bool` にも、`f false` と `f true` のどちらとも違う対角集合があります。したがって `f` は全射になれません。全単射なら全射でもあるので、この二つの型の間には全単射が存在しません。

### Lean での証明

```lean
example : ¬ Nonempty (Bool ≃ Set Bool) := by
  exact TextII.cantorNoEquiv Bool
```

</details>

## 第24問　Bool の要素数を調べる

第23問と同じ結論を、今度は左右の要素数だけで確かめます。入力として使える `Bool` の値はいくつありますか。

有限型の要素数は `Fintype.card` で表せます。

```lean
example : Fintype.card Bool = 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Bool` の値は `false` と `true` で、それぞれ一度ずつ数えると 2 個です。次は、二つの値を使って作れる部分集合を数えます。

### Lean での証明

```lean
example : Fintype.card Bool = 2 := by
  decide
```

</details>

## 第25問　Bool の部分集合を数える

`false` を含めるかどうかを決めたあと、`true` については何通りの選び方が残りますか。

有限型の部分集合の個数を表す公式 `Fintype.card_set` を、第24問の結果と組み合わせます。

```lean
example : Fintype.card (Set Bool) = 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どちらも選ばない `∅`、一方だけの `{false}` と `{true}`、両方の `{false, true}` で、ちょうど `2 ^ 2 = 4` 通りです。二つの入力だけではこの四つに届きません。

### Lean での証明

```lean
example : Fintype.card (Set Bool) = 4 := by
  norm_num [Fintype.card_set, TextII.cantorTwoCard]
```

</details>

## 第26問　要素数で Bool と冪集合の全単射を否定する

第24・25問で求めた二つの個数は、もし全単射があればどんな関係になるでしょうか。

第23問と同じ主張を、第17回で使った `Fintype.card_congr` から導きます。

```lean
example : ¬ Nonempty (Bool ≃ Set Bool) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`Bool` と `Set Bool` の間に全単射があれば、二つの有限型の要素数は等しくなります。しかし一方は 2 個、他方は 4 個です。したがって全単射はありません。第23問は無限の型でも使える対角線論法、今回は有限な二つの型の数え上げを使いました。

### Lean での証明

```lean
example : ¬ Nonempty (Bool ≃ Set Bool) := by
  intro h
  rcases h with ⟨e⟩
  have heq := Fintype.card_congr e
  have h2 := TextII.cantorTwoCard
  have h4 := TextII.cantorTwoPowerCard
  omega
```

</details>

## 第27問　Bool の表から対角集合を求める

`TextII.cantorTwoMap` の二行で、行番号と同じ元を探しましょう。どの行番号が対角集合に入るでしょうか。

| 行番号 | 行に書かれた集合 |
| --- | --- |
| `false` | `{false, true}` |
| `true` | `{false}` |

```lean
example : TextII.cantorDiagonal TextII.cantorTwoMap = ({true} : Set Bool) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`false` は自分の行に入っているので、対角集合から外れます。`true` の行には `false` しかないので、`true` は対角集合に入ります。したがって対角集合は `{true}` です。

### Lean での証明

```lean
example : TextII.cantorDiagonal TextII.cantorTwoMap = ({true} : Set Bool) := by
  ext x
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorTwoMap]
```

</details>

## 第28問　Bool の対角集合と二つの行を比べる

第27問の対角集合は、一行目とはどの元の所属が違いますか。二行目と比べるときも同じ元を使えますか。

表の中で違いを見つけたら、第6問の一般的な証明と照らし合わせましょう。

```lean
example : TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap false ∧ TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
対角集合は `false` を含まず、`false` の行はそれを含みます。また、対角集合は `true` を含み、`true` の行はそれを含みません。行ごとに所属が異なる元を一つずつ示せるので、対角集合は両方の行と異なります。

この表に限れば、二行とも `false` を含むので、`false` を共通の比較相手にしても違いが分かります。表が変わると、この偶然は失われるかもしれません。対角線論法がどの表にも使えるのは、比べる列を行ごとに選び直せるからです。

### Lean での証明

```lean
example : TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap false ∧ TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap true := by
  constructor
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap false
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap true
```

</details>

### 紙で考える課題

自然数で行と列に番号を付けた二値の表 `b` を考えます。`b n m` が `true` のときだけ、列番号 `m` を第 `n` 行の集合 `F n` に入れます。

対角成分 `b n n` を反転してできる列の、`true` の位置を集めてください。これは `F` のどんな集合ですか。第20回第43問を学んだ方は、二値列の対角線論法と今回の `α = ℕ` の場合を比べましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

**二値列の一つの成分を、集合への所属に読み替えます。**

`b : ℕ → TextII.BitSeq` を表とし、`F n = TextII.bitsToSet (b n)` とします。第 $n$ 行の第 $m$ 成分が `true` であることが $m\in F(n)$ です。対角線では $m=n$ なので、表の反転と集合での否定が対応します。

| 第 $n$ 行の第 $n$ 成分 | $n\in F(n)$ | 反転した成分 | $n\in D$ |
| --- | --- | --- | --- |
| `false` | 偽 | `true` | 真 |
| `true` | 真 | `false` | 偽 |

反転してできた列を $d$ とすると、

$$
d(n)=\mathrm{true}
\iff b(n,n)=\mathrm{false}
\iff n\notin F(n).
$$

したがって `true` の位置を集めると、**`F` の対角集合** $D=\{n\mid n\notin F(n)\}$ が得られます。Lean では次の等式です。

```lean
TextII.bitsToSet (TextII.diagonal b) =
  TextII.cantorDiagonal (fun n => TextII.bitsToSet (b n))
```

仮に $d$ が行 $n$ と同じ列なら、対応する集合も等しくなり、$D=F(n)$ です。これは第6問に反します。[第20回第43問](world20.md) は、この対角集合を `α = ℕ`、行を二値列で表した場合に書き下したものです。一般の型でも行と列に同じ型を使えれば、同じ位置で所属を反転できます。

</details>

## 第29問　復号写像は使われていない符号をどう扱うか

ここからは矢印を逆にします。`i : Set α → α` で各部分集合に符号を付け、符号から元の集合を読み取ろうとします。どの集合にも割り当てていない符号 `x` を受け取ったら、どうすればよいでしょうか。

`TextII.cantorDecode i` は、`i S = x` となる `S` があれば一つ選び、なければ `∅` を返します。まず原像がない側の動作を調べます。

```lean
example {α : Type*} (i : Set α → α) (x : α) (hx : ¬ ∃ S : Set α, i S = x) : TextII.cantorDecode i x = ∅ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`hx` が原像の存在を否定するので、復号結果は `∅` です。使われていない符号にも値を定めると、`α` 全体で使える写像になります。

一般の `i` では原像の有無を計算できるとは限りません。復号写像の定義では、存在するかどうかの分岐に古典論理の排中律を使っています。今回の仮定 `hx` で、その分岐のどちらに進むかが決まります。

### Lean での証明

```lean
example {α : Type*} (i : Set α → α) (x : α) (hx : ¬ ∃ S : Set α, i S = x) : TextII.cantorDecode i x = ∅ := by
  unfold TextII.cantorDecode
  rw [dite_eq_right hx]
```

</details>

## 第30問　単射で符号化した集合を復元する

第29問とは違い、今度は実際に使われる符号 `i S` を復号します。復号写像が選んだ原像と、最初の `S` が同じだと分かるのはなぜでしょうか。

原像の存在を示す段階と、その原像がただ一つに決まる段階を分けて考えます。

```lean
example {α : Type*} (i : Set α → α) (hi : Function.Injective i) (S : Set α) : TextII.cantorDecode i (i S) = S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`S` 自身が `i S` の原像です。復号写像は存在の証明 `hex` から `Classical.choose hex` で一つ選び、`Classical.choose_spec hex` がその符号は `i S` だと保証します。ここで `i` の単射性を使うと、選んだ集合は `S` に一致します。

Lean のこの定義は原像の取り出しに古典的選択を使います。単射性が保証するのは、どの原像を選んでも結果が同じだということです。

### Lean での証明

```lean
example {α : Type*} (i : Set α → α) (hi : Function.Injective i) (S : Set α) : TextII.cantorDecode i (i S) = S := by
  have hex : ∃ T : Set α, i T = i S := ⟨S, rfl⟩
  unfold TextII.cantorDecode
  rw [dite_eq_left hex]
  apply hi
  exact Classical.choose_spec hex
```

</details>

## 第31問　復元の等式から復号写像の全射性を得る

第30問では、ある集合を符号化してから復号すると元に戻りました。任意の部分集合を復号結果として得るには、何を入力すればよいでしょうか。

第14回で調べた、片側の逆写像と全射性の関係を思い出しましょう。

```lean
example {α : Type*} (i : Set α → α) (hi : Function.Injective i) : Function.Surjective (TextII.cantorDecode i) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どんな `S` に対しても、符号 `i S` を復号すれば `S` が得られます。復号写像にとって `i` は右逆写像なので、復号写像は全射です。ここでは第30問で得た等式をそのまま使えます。

### Lean での証明

```lean
example {α : Type*} (i : Set α → α) (hi : Function.Injective i) : Function.Surjective (TextII.cantorDecode i) := by
  intro S
  exact ⟨i S, TextII.cantorDecodeEncode i hi S⟩
```

</details>

## 第32問　冪集合から元の型への単射は存在しない

第31問で作れる全射の向きを、第8問が禁止している全射の向きと比べてください。どの仮定に無理があったのでしょうか。

ある符号が、それ自身の表す集合に属するかを問う点に、第22回で扱う Russell の逆理と共通の仕組みがあります。

```lean
example {α : Type*} (i : Set α → α) : ¬ Function.Injective i := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`i : Set α → α` が単射なら、復号写像は `α → Set α` の全射になります。ところがその復号写像にも対角集合があり、必ず値域の外に出ます。この矛盾から `i` は単射ではありえません。

### Lean での証明

```lean
example {α : Type*} (i : Set α → α) : ¬ Function.Injective i := by
  intro hi
  have hs := TextII.cantorDecodeSurj i hi
  exact TextII.cantorNoSurj (TextII.cantorDecode i) hs
```

</details>

## 第33問　逆向きの埋め込みと濃度の比較

第11問で得た濃度の不等式を逆向きにすると、どのような埋め込みが必要ですか。

第32問は一つの写像に対する主張でした。ここでは、その向きの埋め込みが一つもないことを示します。

```lean
example (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
もし `TextII.SizeLE (Set α) α` なら、埋め込み `e : Set α ↪ α` を一つ取り出せます。すると `e.injective` が第32問に反します。第11問の向きには埋め込みがあり、逆向きにはありません。

第29〜32問では復号写像の分岐に排中律、原像を選ぶときに `Classical.choose` を使いました。次の課題では、どの原像も選ばずに同じ結論にたどり着けます。

### Lean での証明

```lean
example (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoReverseInj e e.injective
```

### 第21回のまとめ

#### どの表からも漏れる集合

任意の `f : α → Set α` に対し、対角集合を `D = {a | a ∉ f a}` と置きます。第 `a` 行とは列 `a` で所属が逆になります。もし `f a = D` なら `a ∈ D ↔ a ∉ D` となるので、`D` を出力する行はありません。どんな表を作っても、部分集合をすべて書き出すことはできません。

#### 一点集合と空の型

`a ↦ {a}` は単射です。冪集合への全射は存在しないので全単射もなく、`TextII.SizeLT α (Set α)` が成り立ちます。これが Cantor の定理です。`Empty` には元がなくても、`Set Empty` には空集合が一つあります。ここでも濃度は 0 から 1 に増えます。

#### 濃度に最大はあるか

`α` から `Set α`、さらに `Set (Set α)` へと進むたびに濃度は真に増えます。いずれも同じ宇宙レベルの型です。どの型を最大の候補にしても、そのレベルにもっと大きい濃度の型があります。

#### 矢印を逆にすると

`i : Set α → α` が単射なら、`i S` を `S` に戻す復号写像を作れます。これは `α` から `Set α` への全射になるため、第8問と矛盾します。したがって逆向きの単射はありません。

#### 排中律と選択を使ったところ

第4〜8問では、同値の二つの向きを順に使うだけで矛盾に達します。排中律も選択公理も要りません。第29〜33問の復号写像では、原像があるかを排中律で分け、あるときは `Classical.choose` で一つ選びます。第33問の紙の課題のように、原像の存在をそのまま所属条件に書けば、どちらも使わずに単射を否定できます。

次の[第22回「素朴な集合論の限界」](world22.md) では、Russell の逆理を通して、条件を満たすものをどんな範囲から集められるかを考えます。

</details>

### 紙で考える課題

`i : Set α → α` が単射だと仮定します。復号写像を作らずに

`D = {x | ∃ S : Set α, i S = x ∧ x ∉ S}`

と置き、`d = i D` とします。まず `d ∈ D` を仮定して矛盾を導き、`d ∉ D` を得てください。次に、この否定を使って `d ∈ D` の証人を一つ与えられますか。

どこで単射性を使いましたか。第29〜32問の方法と比べ、排中律も選択公理も要らない理由を説明しましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

**まず、所属の仮定から否定を作ります。**

$i:\mathcal P(\alpha)\to\alpha$ が単射だと仮定し、

$$
D=\{x\mid \exists S\subseteq\alpha,\ i(S)=x\ \land\ x\notin S\},
\qquad d=i(D)
$$

と置きます。$d\in D$ と仮定すると、ある $S$ があって $i(S)=d$ かつ $d\notin S$ です。$d=i(D)$ ですから、$i(S)=i(D)$ です。ここで一度だけ **単射性** を使うと $S=D$ となります。すると $d\notin S$ は $d\notin D$ を意味し、仮定と矛盾します。これで $d\notin D$ を証明できました。

**次に、得られた否定を証人の条件に使います。**

$S=D$ を取ります。$i(D)=d$ は定義どおりで、$d\notin D$ は先ほど証明しました。この二つをそろえると $d\in D$ が従います。これは先ほどの否定と矛盾するので、$i$ は単射ではありえません。

**二つの証明を比べます。**

| 問い | 第29〜32問の復号写像 | この直接証明 |
| --- | --- | --- |
| 原像が存在するか | 各符号で存在の有無を判定します | `d ∈ D` を仮定したときだけ、その仮定から証人を取り出します |
| 原像をどう使うか | 存在するときは `Classical.choose` で復号の値を一つ定めます | 否定を得た後は、`D` 自身を証人に指定します |
| 単射性を使う箇所 | 復号した集合と元の集合を同定します | `i S = i D` から `S = D` を得ます |

直接証明では $d\in D$ と $d\notin D$ のどちらかを先に仮定して場合分けする手順はありません。最初の議論で証明した否定を、そのまま次の議論で使います。すべての符号に対して原像を選ぶ必要もないため、排中律も選択公理も要りません。

[補助教材](../Test/World21Supplement.lean) の `World21.directNoInj` と `World21.directNoEmbedding` がこの証明です。`#print axioms` の出力を `TextII.cantorNoReverseInj` と比べてください。

</details>
