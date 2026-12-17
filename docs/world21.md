# 第21回　Cantorの定理

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全33問。対角集合を作り、冪集合の濃度が真に大きいことを示すことが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World21Supplement.lean)

## 第1問　冪集合への所属条件

`Set α` は型 α の部分集合全体、`Set.powerset A` は指定された集合 A の部分集合全体です。今回は両者を区別して使います。

```lean
example {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
B が A の冪集合の元であることは、B の元がすべて A に属することです。所属を一段ほどくと部分集合の関係が現れます。

### Lean での証明

```lean
example {α : Type*} (A B : Set α) : B ∈ Set.powerset A ↔ B ⊆ A := by
  rfl
```

</details>

## 第2問　集合は自身の冪集合に属する

写像 f が元 a に部分集合 f(a) を割り当てます。対角集合 D は、a 自身が f(a) に入らないような a を集めた集合です。

ここで示すのは `A ∈ 𝒫 A` です。

```lean
example {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A は自身の部分集合なので、A はその冪集合に属します。ここで所属先は A から新しく作った集合です。

### Lean での証明

```lean
example {α : Type*} (A : Set α) : A ∈ Set.powerset A := by
  intro x hx
  exact hx
```

</details>

## 第3問　対角集合への所属条件

対角集合は、自分の像に属するかどうかを反転して作ります。a は元、f a は部分集合、a ∈ f a は命題です。

```lean
example {α : Type*} (f : α → Set α) (a : α) : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対角集合は各 x について、x が f x に入らないときだけ x を採用します。したがって f x とは少なくとも x の所属が逆になります。

### Lean での証明

```lean
example {α : Type*} (f : α → Set α) (a : α) : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := by
  rfl
```

</details>

## 第4問　論理の準備：P と否定の同値から否定を得る

同値 P ↔ ¬ P を仮定して、その順方向だけを使って ¬ P を証明します。排中律は必要ありません。

```lean
example (P : Prop) (h : P ↔ ¬ P) : ¬ P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
P とその否定が同値だと仮定します。もし P なら順方向から ¬P も得られて矛盾するので、まず ¬P が導かれます。

### Lean での証明

```lean
example (P : Prop) (h : P ↔ ¬ P) : ¬ P := by
  intro hp
  have hn : ¬ P := h.mp hp
  exact hn hp
```

</details>

## 第5問　命題とその否定は同値にならない

P が真でも偽でも矛盾が生じることを調べます。まず P の証明があったらその否定をどう作れるか考えます。

```lean
example (P : Prop) : ¬ (P ↔ ¬ P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
P から ¬P を得られるなら、P を仮定して矛盾するから ¬P が成り立つ。同値の逆向きを使うと今度は P が得られ、先ほどの ¬P と矛盾する。

### Lean での証明

```lean
example (P : Prop) : ¬ (P ↔ ¬ P) := by
  intro h
  have hn : ¬ P := TextII.cantorNegOfIff P h
  have hp : P := h.mpr hn
  exact hn hp
```

</details>

## 第6問　対角集合はどの像とも異なる

集合が異なることを示すには、一つの元の所属条件が異なるだけで十分です。ここでは入力 a 自身を使います。

```lean
example {α : Type*} (f : α → Set α) (a : α) : TextII.cantorDiagonal f ≠ f a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対角集合が f x と等しければ、x の所属は自分自身の否定と同値になります。矛盾するので、どの x を選んでも両者は違います。

### Lean での証明

```lean
example {α : Type*} (f : α → Set α) (a : α) : TextII.cantorDiagonal f ≠ f a := by
  intro h
  have hi : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := TextII.cantorMemDiagonal f a
  rw [← h] at hi
  exact TextII.cantorNotIffNot (a ∈ TextII.cantorDiagonal f) hi
```

</details>

## 第7問　対角集合は写像の像に含まれない

もし D がある f(a) と一致したら、a が D に入ることと入らないことが同値になります。まずこの論理的な矛盾を切り出しましょう。

ここで示すのは `TextII.cantorDiagonal f ∉ range f` です。

```lean
example {α : Type*} (f : α → Set α) : TextII.cantorDiagonal f ∉ Set.range f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対角集合が像に入るなら、それに写る入力が一つは存在します。どの入力についても値が異なると分かったので、そのような証人はありません。

### Lean での証明

```lean
example {α : Type*} (f : α → Set α) : TextII.cantorDiagonal f ∉ Set.range f := by
  intro h
  rcases h with ⟨a, ha⟩
  exact TextII.cantorDiagonalNe f a ha.symm
```

</details>

## 第8問　冪集合への全射は存在しない

もし D がある f(a) と一致したら、a が D に入ることと入らないことが同値になります。まずこの論理的な矛盾を切り出しましょう。

任意の型と任意の写像について証明します。有限性、無限性、非空性、排中律は仮定していません。

```lean
example {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
f が全射なら、自分の像に入らない元を集めた対角集合 D にも原像 a がある。f(a) = D を定義に代入すれば、a ∈ D と a ∉ D が同値になる。どちらを仮定しても矛盾する。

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

## 第9問　自分自身は一元集合に属する

a を一点集合 {a} に送れば元を失わずに冪集合へ移せます。全射を否定する対角線論法と組み合わせて濃度を比べましょう。

ここで示すのは `a ∈ TextII.cantorSingleton a` です。

```lean
example {α : Type*} (a : α) : a ∈ TextII.cantorSingleton a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x を唯一の元とする集合には x が属します。この所属をもう一方の一点集合へ移すと、もとの二元を比較できます。

### Lean での証明

```lean
example {α : Type*} (a : α) : a ∈ TextII.cantorSingleton a := by
  exact Set.mem_singleton_iff.mpr rfl
```

</details>

## 第10問　一元集合への写像は単射

a を一点集合 {a} に送れば元を失わずに冪集合へ移せます。全射を否定する対角線論法と組み合わせて濃度を比べましょう。

途中で `a ∈ TextII.cantorSingleton a` が分かると、どの条件に使えるでしょうか。

```lean
example {α : Type*} : Function.Injective (TextII.cantorSingleton (α := α)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
{x} = {y} なら、x は {y} にも属するので x = y です。元を一点集合に包んでも区別は失われません。

### Lean での証明

```lean
example {α : Type*} : Function.Injective (TextII.cantorSingleton (α := α)) := by
  intro a b h
  have ha : a ∈ TextII.cantorSingleton a := TextII.cantorSingletonMem a
  rw [h] at ha
  exact Set.mem_singleton_iff.mp ha
```

</details>

## 第11問　冪集合の濃度は元の集合以上

a を一点集合 {a} に送れば元を失わずに冪集合へ移せます。全射を否定する対角線論法と組み合わせて濃度を比べましょう。

ここで示すのは `TextII.SizeLE α (Set α)` です。

```lean
example (α : Type*) : TextII.SizeLE α (Set α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各元をその一点集合に送る写像は単射です。したがって元の集合の濃度は冪集合の濃度以下になります。

### Lean での証明

```lean
example (α : Type*) : TextII.SizeLE α (Set α) := by
  exact ⟨TextII.cantorSingletonEmbedding α⟩
```

</details>

## 第12問　冪集合との全単射は存在しない

a を一点集合 {a} に送れば元を失わずに冪集合へ移せます。全射を否定する対角線論法と組み合わせて濃度を比べましょう。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。

```lean
example (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
全単射があれば、特にすべての部分集合を出力する全射になります。対角集合が必ず像から漏れるので、そのような全単射は存在しません。

### Lean での証明

```lean
example (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoSurj e e.surjective
```

</details>

## 第13問　Cantorの定理

濃度が真に小さいことは、単射の存在と全単射の不存在の二つを意味します。第18ワールドの `SizeLT` を再利用します。

```lean
example (α : Type*) : TextII.SizeLT α (Set α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各元 a を一点集合 {a} に送る写像は単射である。一方、対角集合を使うと元の集合から冪集合への全射は存在し得ない。したがって全単射もなく、冪集合の濃度が真に大きい。

### Lean での証明

```lean
example (α : Type*) : TextII.SizeLT α (Set α) := by
  constructor
  exact TextII.cantorSizeLE α
  exact TextII.cantorNoEquiv α
```

</details>

## 第14問　空集合の冪集合は空ではない

空の型から出る写像も考えられます。空の型の部分集合は空集合ただ一つです。その部分集合の集まりが空かどうか考えましょう。

ここで示すのは `Nonempty (Set Empty)` です。

```lean
example : Nonempty (Set Empty) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
空集合の部分集合として空集合自身を選べます。出発点に元が一つもなくても、冪集合には少なくとも一つ元があります。

### Lean での証明

```lean
example : Nonempty (Set Empty) := by
  exact ⟨(∅ : Set Empty)⟩
```

</details>

## 第15問　空集合の部分集合は空集合だけ

空集合と、空集合をただ一つの元として含む集合は異なります。`Set Empty` の元がすべて空集合と一致することを示します。

```lean
example (S : Set Empty) : S = ∅ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
空集合の部分集合に元があると、その元は空集合にも属してしまいます。よって空集合の部分集合は空集合自身に限られます。

### Lean での証明

```lean
example (S : Set Empty) : S = ∅ := by
  apply Set.ext
  intro x
  cases x
```

</details>

## 第16問　空集合にもCantorの定理が成立

空の型から出る写像も考えられます。空の型の部分集合は空集合ただ一つです。その部分集合の集まりが空かどうか考えましょう。

ここで示すのは `TextII.SizeLT Empty (Set Empty)` です。

```lean
example : TextII.SizeLT Empty (Set Empty) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
空の型からその冪集合への単射は空の写像で与えられる。一方、冪集合には空集合が一つの元として含まれているので、空の型からの写像は全射になれない。よって真の大小が成り立つ。

### Lean での証明

```lean
example : TextII.SizeLT Empty (Set Empty) := by
  exact TextII.cantorStrict Empty
```

</details>

## 第17問　三元集合の例：対角集合を計算

f(1) は 1 と 2 の集合、f(2) は空集合、f(3) は 1 と 3 の集合です。対角成分を反転すると 2 だけが残ります。

```lean
example : TextII.cantorDiagonal TextII.cantorThreeMap = ({TextII.CantorThree.two} : Set TextII.CantorThree) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
三つの入力について、自分が自分の行き先に含まれるかを調べます。含まれなかったのは `two` だけなので、対角集合はその一点集合です。

### Lean での証明

```lean
example : TextII.cantorDiagonal TextII.cantorThreeMap = ({TextII.CantorThree.two} : Set TextII.CantorThree) := by
  apply Set.ext
  intro x
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorThreeMap]
```

</details>

## 第18問　三元集合の例：対角集合はどの像とも異なる

各行の見出しが、その行に書かれた集合に入っているかを調べます。入っていなかった行の見出しだけを対角集合に入れます。

すべての場合を再計算せず、一般定理を使います。

```lean
example (x : TextII.CantorThree) : TextII.cantorDiagonal TextII.cantorThreeMap ≠ TextII.cantorThreeMap x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
入力ごとに自分自身の所属が対角集合と行き先とで異なります。三つの値を一つずつ比較し直さなくても、同じ理由で全ての一致を排除できます。

### Lean での証明

```lean
example (x : TextII.CantorThree) : TextII.cantorDiagonal TextII.cantorThreeMap ≠ TextII.cantorThreeMap x := by
  exact TextII.cantorDiagonalNe TextII.cantorThreeMap x
```

</details>

## 第19問　冪集合をもう一度取ると濃度は増える

型 α に仮定を置かない定理は、α 自体が冪集合のときにも適用できます。任意の候補より大きな濃度を一つ作りましょう。

ここで示すのは `TextII.SizeLT (Set α) (Set (Set α))` です。

```lean
example (α : Type*) : TextII.SizeLT (Set α) (Set (Set α)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
冪集合もまた一つの集合なので、そこにもう一度 Cantor の定理を適用できます。部分集合の族を集めると、濃度はもう一段大きくなります。

### Lean での証明

```lean
example (α : Type*) : TextII.SizeLT (Set α) (Set (Set α)) := by
  exact TextII.cantorStrict (Set α)
```

</details>

## 第20問　冪集合の階層をさらに進める

型 α に仮定を置かない定理は、α 自体が冪集合のときにも適用できます。任意の候補より大きな濃度を一つ作りましょう。

ここで示すのは `TextII.SizeLT (Set (Set α)) (Set (Set (Set α)))` です。

```lean
example (α : Type*) : TextII.SizeLT (Set (Set α)) (Set (Set (Set α))) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
冪集合を繰り返し取るたびに、直前の集合の濃度を真に超えます。この操作には有限回で止まる最大の段階はありません。

### Lean での証明

```lean
example (α : Type*) : TextII.SizeLT (Set (Set α)) (Set (Set (Set α))) := by
  exact TextII.cantorStrict (Set (Set α))
```

</details>

## 第21問　濃度には最大のものがない

任意の型 α より濃度が真に大きい型が、同じ宇宙レベルに存在します。宇宙レベルと濃度は異なる概念です。

```lean
example (α : Type cantorU) : ∃ β : Type cantorU, TextII.SizeLT α β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どんな集合を最大の候補にしても、その冪集合はさらに大きい濃度を持ちます。候補自身から反例が作れることがポイントです。

### Lean での証明

```lean
example (α : Type cantorU) : ∃ β : Type cantorU, TextII.SizeLT α β := by
  exact ⟨Set α, TextII.cantorStrict α⟩
```

</details>

## 第22問　二元集合から冪集合への単射

二元集合を `Bool` で表します。`false` と `true` の二つを、それぞれ含めるかどうかで部分集合を区別できます。

二つの入力に対して出力が等しいと仮定します。出力のどの情報から元の入力を復元できるでしょうか。

```lean
example : Function.Injective (TextII.cantorSingleton (α := Bool)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`false` と `true` の行き先はそれぞれの一点集合である。二つの一点集合が等しければ、一方の唯一の元は他方にも入るので元が一致する。よってこの写像は単射である。

### Lean での証明

```lean
example : Function.Injective (TextII.cantorSingleton (α := Bool)) := by
  exact TextII.cantorSingletonInj
```

</details>

## 第23問　Cantorの定理による証明

二元集合を `Bool` で表します。`false` と `true` の二つを、それぞれ含めるかどうかで部分集合を区別できます。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。

```lean
example : ¬ Nonempty (Bool ≃ Set Bool) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`Bool` とその冪集合の間に全単射があれば、特に `Bool` から冪集合への全射がある。Cantor の定理はどの型にも適用でき、この全射の存在を否定する。

### Lean での証明

```lean
example : ¬ Nonempty (Bool ≃ Set Bool) := by
  exact TextII.cantorNoEquiv Bool
```

</details>

## 第24問　二元集合の要素数は2

二元集合を `Bool` で表します。`false` と `true` の二つを、それぞれ含めるかどうかで部分集合を区別できます。

まず手で候補を挙げてから、有限個の計算で予想を確かめます。

```lean
example : Fintype.card Bool = 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの異なる値を一度ずつ数えると要素数は 2 です。この個数を基に、次に部分集合の選び方を数えられます。

### Lean での証明

```lean
example : Fintype.card Bool = 2 := by
  decide
```

</details>

## 第25問　二元集合の冪集合の要素数は4

有限型の部分集合全体の個数は 2 の元の個数乗です。`Fintype.card_set` はこの公式を表します。

```lean
example : Fintype.card (Set Bool) = 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの元のそれぞれに含めるかどうかの二通りがあります。全部で 2² = 4 通りとなり、この小さな例でも濃度は増えます。

### Lean での証明

```lean
example : Fintype.card (Set Bool) = 4 := by
  norm_num [Fintype.card_set, TextII.cantorTwoCard]
```

</details>

## 第26問　要素数による全単射の不存在

二元集合を `Bool` で表します。`false` と `true` の二つを、それぞれ含めるかどうかで部分集合を区別できます。

ここではCantorの定理を使わず、有限集合の要素数を比較して同じ結論を得ます。

```lean
example : ¬ Nonempty (Bool ≃ Set Bool) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`Bool` の元は二つである。各元を入れるかどうかの選択が独立に二通りあるので、冪集合には四つの元がある。有限な二集合の要素数が異なるから全単射は存在しない。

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

## 第27問　対角集合を求める

`false` は自分の像に属し、`true` は自分の像に属しません。反転した対角集合は `true` だけを含みます。

```lean
example : TextII.cantorDiagonal TextII.cantorTwoMap = ({true} : Set Bool) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`false` の像は二元すべてを含むので `false` 自身も入る。`true` の像は `false` しか含まないので `true` 自身は入らない。よって自分の像に入らない元は `true` だけである。

### Lean での証明

```lean
example : TextII.cantorDiagonal TextII.cantorTwoMap = ({true} : Set Bool) := by
  apply Set.ext
  intro x
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorTwoMap]
```

</details>

## 第28問　二つの像と異なる

二元集合を `Bool` で表します。`false` と `true` の二つを、それぞれ含めるかどうかで部分集合を区別できます。

二つの不一致を別々に示します。

```lean
example : TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap false ∧ TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
対角集合は `false` の所属について `false` の像と異なり、`true` の所属について `true` の像と異なる。どちらの場合も所属の違う元を一つ示せるので集合は等しくない。

### Lean での証明

```lean
example : TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap false ∧ TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap true := by
  constructor
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap false
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap true
```

</details>

## 第29問　復号写像：原像がない場合

冪集合から元の集合へ単射があると仮定します。符号を元の部分集合に戻す操作が作れれば、禁止されている全射が得られます。

式を整理して `(if h : ∃ S, i S = x then Classical.choose h else ∅) = ∅` という形で考えてみましょう。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {α : Type*} (i : Set α → α) (x : α) (hx : ¬ ∃ S : Set α, i S = x) : TextII.cantorDecode i x = ∅ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
集合を表す符号として使われていない入力には空集合を返します。これで復号写像の値が入力の全域で定まります。

### Lean での証明

```lean
example {α : Type*} (i : Set α → α) (x : α) (hx : ¬ ∃ S : Set α, i S = x) : TextII.cantorDecode i x = ∅ := by
  classical
  unfold TextII.cantorDecode
  rw [dite_eq_right hx]
```

</details>

## 第30問　単射で符号化した集合を復元できる

単射なら符号 i S から元の集合 S が復元できます。`Classical.choose` は原像の存在証明から証人を選びます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {α : Type*} (i : Set α → α) (hi : Function.Injective i) (S : Set α) : TextII.cantorDecode i (i S) = S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
ある集合に割り当てた符号には、その集合が原像として存在します。符号化が単射ならほかに原像がないので、復号結果は必ず元の集合です。

### Lean での証明

```lean
example {α : Type*} (i : Set α → α) (hi : Function.Injective i) (S : Set α) : TextII.cantorDecode i (i S) = S := by
  classical
  have hex : ∃ T : Set α, i T = i S := ⟨S, rfl⟩
  unfold TextII.cantorDecode
  rw [dite_eq_left hex]
  apply hi
  exact Classical.choose_spec hex
```

</details>

## 第31問　復号写像は全射

冪集合から元の集合へ単射があると仮定します。符号を元の部分集合に戻す操作が作れれば、禁止されている全射が得られます。

終域の元を先に固定します。それに写る入力を具体的にどう選ぶかがポイントです。

```lean
example {α : Type*} (i : Set α → α) (hi : Function.Injective i) : Function.Surjective (TextII.cantorDecode i) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どの集合にも、その集合自身を符号化した入力があります。復号すると元に戻るため、この復号写像は全射です。

### Lean での証明

```lean
example {α : Type*} (i : Set α → α) (hi : Function.Injective i) : Function.Surjective (TextII.cantorDecode i) := by
  intro S
  exact ⟨i S, TextII.cantorDecodeEncode i hi S⟩
```

</details>

## 第32問　発展：冪集合から元の集合への単射は存在しない

すべての部分集合を元として重複なく符号化できると、すべての部分集合を復号できる全射が存在してしまいます。これは普遍集合の不存在に対応する型理論上の補足です。

```lean
example {α : Type*} (i : Set α → α) : ¬ Function.Injective i := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
冪集合から元の集合へ単射があると、符号を復号して逆向きの全射を作れます。これは対角集合を必ず取りこぼすという結論に反します。

### Lean での証明

```lean
example {α : Type*} (i : Set α → α) : ¬ Function.Injective i := by
  intro hi
  have hs := TextII.cantorDecodeSurj i hi
  exact TextII.cantorNoSurj (TextII.cantorDecode i) hs
```

</details>

## 第33問　総仕上げ：逆方向のEmbeddingも存在しない

冪集合から元の集合へ単射があると仮定します。符号を元の部分集合に戻す操作が作れれば、禁止されている全射が得られます。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。

```lean
example (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
埋め込みを一つ与えれば、その中から単射を取り出せます。逆向きの単射の不存在から、逆向きの埋め込みも存在しません。

### Lean での証明

```lean
example (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  intro h
  rcases h with ⟨e⟩
  exact TextII.cantorNoReverseInj e e.injective
```

</details>
