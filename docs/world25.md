# 第25回　自然数を集合から作る

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全44問。空集合に後者を繰り返すところから始め、なぜ帰納法で「すべての自然数」について証明できるのかを考えます。

| 問題 | 調べること |
| --- | --- |
| 第1〜10問 | 所属関係 `E` を使って 0、1、2、3 を作ります。 |
| 第11〜20問 | 帰納的な部分集合の共通部分を取り、最小性と一意性を示します。 |
| 第21〜30問 | ω の最小性から、0 からの帰納法と 1 からの帰納法を導きます。 |
| 第31〜38問 | 後者についての二つの性質を、一般の所属関係と自然数の順序で調べます。 |
| 第39〜44問 | Lean の `ℕ` 上で再帰により加法を定め、帰納法で通常の加法との一致を示します。 |

第7・20・44問の紙の課題は、解答を開かずに読めます。[補足教材](../Test/World25Supplement.lean) には、各課題を検算する証明と、第38問で使う二元循環の禁止を一行ずつ書いた証明があります。

ゲームと同じ証明を通常の Lean で試すには、ファイルの冒頭に次の二行を置きます。

```lean
import Game.Topics.NaturalConstruction
open Set
```

## 第1問　集合自身は後者に属する

第23回第21問で調べた後者 `s x = x ∪ {x}` には、`x` 自身が入ります。所属条件のどちらの側を使えば分かりますか。

`E y x` を「`y` は `x` に属する」と読みます。`TextII.SuccessorSpec` をすべての `x` に要求したものが `TextII.SuccMapSpec E s` です。`hs x y` は `E y (s x) ↔ E y x ∨ y = x` を表します。

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x : U) : E x (s x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x` が空でも `x = x` は成り立ちます。後者に新しく加えるのは、この `x` 自身です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x : U) : E x (s x) := by
  apply (hs x x).mpr
  right
  rfl
```

</details>

## 第2問　もとの元は後者にも属する

第1問で `x` 自身を加えたとき、もともと `x` に入っていた `y` はどうなりますか。

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (hy : E y x) : E y (s x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`y` がもとの元だと分かれば、それだけで後者に入ります。後者を取る操作は、すでにある元を残します。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (hy : E y x) : E y (s x) := by
  apply (hs x y).mpr
  left
  exact hy
```

</details>

## 第3問　1 の唯一の元は 0

空集合 `z` を 0、その後者 `s z` を 1 と呼びます。第1・2問の二通りの入り方のうち、1 ではどちらが残りますか。

`hz : TextII.EmptySpec E z` は `∀ x, ¬ E x z` という仮定です。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.oneOf z s) ↔ x = z := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`z` には元がないので、`s z` に入るのは `z` だけです。集合として書くと `1 = {0} = {∅}` です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.oneOf z s) ↔ x = z := by
  change E x (s z) ↔ x = z
  rw [hs z x]
  have hn : ¬ E x z := hz x
  simp [hn]
```

</details>

## 第4問　2 の元は 0 と 1

1 は 0 だけを含みます。1 の後者を 2 とすると、そこには何が加わりますか。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.twoOf z s) ↔ x = z ∨ x = TextII.oneOf z s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2 の元は、1 に入っていた 0 と、1 自身です。`2 = {0, 1}` と書けます。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.twoOf z s) ↔ x = z ∨ x = TextII.oneOf z s := by
  change E x (s (TextII.oneOf z s)) ↔ _
  rw [hs (TextII.oneOf z s) x]
  rw [TextII.memOne E z s hz hs x]
```

</details>

## 第5問　3 の元は 0、1、2

第4問の 2 をもう一度後者に進めると、3 の所属条件の括弧はどこに付きますか。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.threeOf z s) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
3 は 2 の後者です。したがって `x` が 3 に入るのは、2 に入るか、2 自身に等しいときです。第4問により前者は「0 または 1 に等しい」と言い換えられます。合わせて `3 = {0, 1, 2}` です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.threeOf z s) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s := by
  change E x (s (TextII.twoOf z s)) ↔ _
  rw [hs (TextII.twoOf z s) x]
  rw [TextII.memTwo E z s hz hs x]
```

</details>

## 第6問　1 は 2 の元

`1 ∈ 2` と `1 ⊆ 2` の二つを続けて調べます。まず、2 が誰の後者かに注目すると、元を列挙せずに所属を示せますか。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : E (TextII.oneOf z s) (TextII.twoOf z s) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
2 は 1 の後者です。どの集合も自分の後者に属するので、1 は 2 に属します。ここでは 0 の空性を使っていません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : E (TextII.oneOf z s) (TextII.twoOf z s) := by
  exact TextII.selfMemSucc E s hs (TextII.oneOf z s)
```

</details>

## 第7問　1 は 2 の部分集合

第6問の `1 ∈ 2` を `1 ⊆ 2` に替えます。今度は 1 自身と 1 の元のどちらに注目しますか。

`TextII.ObjectSubset E A B` は `∀ x, E x A → E x B` のことです。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : TextII.ObjectSubset E (TextII.oneOf z s) (TextII.twoOf z s) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
1 の元を任意に一つ取ります。第2問により、その元は 1 の後者にも属します。1 の後者は 2 ですから、1 は 2 の部分集合です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : TextII.ObjectSubset E (TextII.oneOf z s) (TextII.twoOf z s) := by
  intro x hx
  exact TextII.memSuccOfMem E s hs (TextII.oneOf z s) x hx
```

</details>

### 紙で考える課題

0、1、2、3 を、数字を使わずに `∅` と波括弧で書いてください。`m, n` がこの四つを動くとき、`m ∈ n` と `m ⊆ n` の真偽を表にしましょう。`m ∈ n` と `m < n` はいつ一致しますか。所属から包含が従うことも確かめてください。

<details>
<summary>紙の課題の解答例を開く</summary>

**後者を取るたびに、それまでの集合自身を新しい元に加えます。**

| 数 | 一つ前までの数で書いた集合 | 空集合と波括弧で書いた集合 |
| --- | --- | --- |
| 0 | `∅` | `∅` |
| 1 | `{0}` | `{∅}` |
| 2 | `{0, 1}` | `{∅, {∅}}` |
| 3 | `{0, 1, 2}` | `{∅, {∅}, {∅, {∅}}}` |

次の表は、行が $m$、列が $n$ です。各欄の左は $m\in n$、右は $m\subseteq n$ の真偽を表します。○ は真、× は偽です。

| $m$ と $n$ | 0 | 1 | 2 | 3 |
| --- | :---: | :---: | :---: | :---: |
| 0 | ×／○ | ○／○ | ○／○ | ○／○ |
| 1 | ×／× | ×／○ | ○／○ | ○／○ |
| 2 | ×／× | ×／× | ×／○ | ○／○ |
| 3 | ×／× | ×／× | ×／× | ×／○ |

例えば $1\in 2$ は、2 の元を並べたときに 1 自身が現れることです。$1\subseteq 2$ は、1 の唯一の元である 0 が 2 にも入ることです。

左が ○ の欄はすべて右も ○ です。この四つの数では $m\in n\iff m<n$、$m\subseteq n\iff m\le n$ が成り立ちます。対角線では包含だけが成り立つので、逆向きの「包含なら所属」は言えません。

この対応は自然数の作り方によるものです。一般の集合では、例えば $A=\{\varnothing\}$、$B=\{A\}$ とすると $A\in B$ ですが、$\varnothing\notin B$ なので $A\not\subseteq B$ です。

</details>

## 第8問　帰納的集合は 1 と 2 を含む

0 を含み、どの元についてもその後者を含む集合を「帰納的集合」と呼びます。この二条件だけで 2 まで進めますか。

ここからは対象を集めた集合 `I : Set U` を考えます。`z ∈ I` は Lean の集合への所属、`E x z` は対象どうしの関係です。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : s z ∈ I ∧ s (s z) ∈ I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`hI.1` が 0 の所属を与えます。`hI.2` を一度使うと 1、もう一度使うと 2 の所属が得られます。出発点と次へ進む規則の両方を使いました。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : s z ∈ I ∧ s (s z) ∈ I := by
  have h0 : z ∈ I := hI.1
  have h1 : s z ∈ I := hI.2 z h0
  have h2 : s (s z) ∈ I := hI.2 (s z) h1
  exact ⟨h1, h2⟩
```

</details>

## 第9問　3 は 0、1、2 のどれでもない

3 が自分の元のどれかと同じなら、どんな所属が生じますか。ここでは、どの対象も自分自身に属さないことを `hNo` として仮定します。

左辺の 3 は型 `U` の対象です。右辺の三つを集めた集合には Lean の `∈` を使います。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : TextII.threeOf z s ∉ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
3 が 0、1、2 のどれかなら、第5問の所属条件により 3 が 3 自身に属します。`hNo` に反するので、3 は三つのどれとも一致しません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : TextII.threeOf z s ∉ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  intro h
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  apply hNo (TextII.threeOf z s)
  apply (TextII.memThree E z s hz hs (TextII.threeOf z s)).mpr
  rcases h with h0 | h1 | h2
  exact Or.inl (Or.inl h0)
  exact Or.inl (Or.inr h1)
  exact Or.inr h2
```

</details>

## 第10問　0、1、2 だけの集合は帰納的でない

0、1、2 をそろえたところで止めると、第8問の帰納性のどちらの条件が破れますか。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : ¬ TextII.IsInductiveSet z s ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
集合 `{0, 1, 2}` が帰納的だと仮定します。2 が入るので、その後者の 3 も入ります。これは第9問に反します。したがって、この集合は帰納的ではありません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : ¬ TextII.IsInductiveSet z s ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  intro hI
  have h2 : TextII.twoOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by simp
  have h3 : TextII.threeOf z s ∈ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := hI.2 (TextII.twoOf z s) h2
  exact TextII.threeNotMember E z s hz hs hNo h3
```

</details>

## 第11問　出発点 I 自身も候補に含まれる

帰納的集合 `I` から、余分な元を取り除きたいと考えます。`I` の中で帰納的な部分集合を集めた族には、少なくとも一つ候補があるでしょうか。

`TextII.inductiveSubsets z s I` の元は、`J ⊆ I` と帰納性をともに満たす集合 `J` です。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : I ∈ TextII.inductiveSubsets z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`I ⊆ I` はいつでも成り立ち、`I` は仮定により帰納的です。したがって `I` 自身が候補です。部分集合にはもとの集合も含めます。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : I ∈ TextII.inductiveSubsets z s I := by
  constructor
  intro x hx
  exact hx
  exact hI
```

</details>

## 第12問　共通部分 ω への所属条件

どの候補を選んでも残る元だけを集めると、何ができるでしょうか。第11問の族の共通部分 `⋂₀ TextII.inductiveSubsets z s I` を `TextII.omegaOf z s I` と定め、ω と書きます。

`Set.mem_sInter` は「共通部分に入る」を「族の全メンバーに入る」と読み替える定理です。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) : x ∈ TextII.omegaOf z s I ↔ ∀ J : Set U, J ⊆ I → TextII.IsInductiveSet z s J → x ∈ J := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
ω に入ることは、`I` の部分集合で帰納的なものすべてに入ることと同値です。この所属条件を、ω の元を取り出すときにも、元が入ることを示すときにも使います。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) : x ∈ TextII.omegaOf z s I ↔ ∀ J : Set U, J ⊆ I → TextII.IsInductiveSet z s J → x ∈ J := by
  constructor
  intro hx J hJI hJ
  exact Set.mem_sInter.mp hx J ⟨hJI, hJ⟩
  intro hx
  apply Set.mem_sInter.mpr
  intro J hJ
  exact hx J hJ.1 hJ.2
```

</details>

## 第13問　ω は 0 を含む

第12問の共通部分を取るとき、0 を含まない候補が一つでもあるでしょうか。各候補について何を仮定できるかに注目します。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) : z ∈ TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
候補はすべて帰納的なので、必ず `z` を含みます。よってその共通部分 ω にも `z` が入ります。この段階では `I` 自身の帰納性は使いません。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) : z ∈ TextII.omegaOf z s I := by
  apply (TextII.memOmega z s I z).mpr
  intro J hJI hJ
  exact hJ.1
```

</details>

## 第14問　ω は後者について閉じている

`x` がすべての候補に残るとします。その後者 `s x` も、一つも漏れずに同じ候補に入るでしょうか。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) (hx : x ∈ TextII.omegaOf z s I) : s x ∈ TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
候補 `J` を固定すると、`x ∈ ω` から `x ∈ J` が得られます。`J` は帰納的なので `s x ∈ J` です。これがどの候補でも成り立つため、`s x ∈ ω` です。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) (hx : x ∈ TextII.omegaOf z s I) : s x ∈ TextII.omegaOf z s I := by
  apply (TextII.memOmega z s I (s x)).mpr
  intro J hJI hJ
  have hxJ : x ∈ J := (TextII.memOmega z s I x).mp hx J hJI hJ
  exact hJ.2 x hxJ
```

</details>

## 第15問　ω 自身は帰納的集合

第13・14問の結論を並べると、第8問で定義したどの性質がそろいますか。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) : TextII.IsInductiveSet z s (TextII.omegaOf z s I) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
0 が ω に入り、ω の元の後者も ω に入ります。この二条件をまとめたものが、ω 自身の帰納性です。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) : TextII.IsInductiveSet z s (TextII.omegaOf z s I) := by
  constructor
  exact TextII.omegaZero z s I
  intro x hx
  exact TextII.omegaSucc z s I x hx
```

</details>

## 第16問　ω は出発点 I の部分集合

第15問では `I` の帰納性を使いませんでした。今度は `ω ⊆ I` を示すために、どこで `hI` が必要でしょうか。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : TextII.omegaOf z s I ⊆ I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第11問により、帰納的な `I` 自身も候補の一つです。すべての候補に属する元なら、特に `I` に入ります。これで ω も `I` の帰納的部分集合だと分かりました。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : TextII.omegaOf z s I ⊆ I := by
  intro x hx
  exact Set.mem_sInter.mp hx I (TextII.inductiveCandidate z s I hI)
```

</details>

## 第17問　二つの帰納的集合の共通部分

二つの帰納的集合 `I` と `K` があり、どちらが大きいかは分かりません。重なった部分だけでも、0 から次々と後者へ進めますか。

```lean
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.IsInductiveSet z s (I ∩ K) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
0 は両方の集合に入ります。また、共通部分の元の後者は、両方の集合の閉性によって共通部分に残ります。よって `I ∩ K` は帰納的です。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.IsInductiveSet z s (I ∩ K) := by
  constructor
  exact ⟨hI.1, hK.1⟩
  intro x hx
  exact ⟨hI.2 x hx.1, hK.2 x hx.2⟩
```

</details>

## 第18問　共通部分を I の中で見る

第17問の `I ∩ K` を ω の候補にするには、帰納性のほかに何を示す必要がありますか。ここでは帰納性をいったん外して考えます。

```lean
example {U : Type*} (I K : Set U) : I ∩ K ⊆ I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`x ∈ I ∩ K` とすると、`x ∈ I` と `x ∈ K` がともに成り立ちます。最初の条件を取り出せば `x ∈ I` です。したがって `I ∩ K ⊆ I` です。

### Lean での証明

```lean
example {U : Type*} (I K : Set U) : I ∩ K ⊆ I := by
  intro x hx
  exact hx.1
```

</details>

## 第19問　ω はどの帰納的集合にも含まれる

`I` の外の元も含むかもしれない帰納的集合 `K` に、ω の元がすべて入ることをどう示しますか。

`K ⊆ I` は仮定されていません。第17・18問で調べた集合なら、`I` の中の候補として使えます。

```lean
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I ⊆ K := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`I ∩ K` は `I` の中の帰納的部分集合です。したがって ω の元はすべて `I ∩ K` に入り、特に `K` に入ります。第15問の帰納性と合わせて、ω が最小の帰納的集合だと分かります。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I ⊆ K := by
  intro x hx
  have hSub : I ∩ K ⊆ I := TextII.natInterSubset I K
  have hInd : TextII.IsInductiveSet z s (I ∩ K) := TextII.interInductive z s I K hI hK
  have h : x ∈ I ∩ K := (TextII.memOmega z s I x).mp hx (I ∩ K) hSub hInd
  exact h.2
```

</details>

## 第20問　ω は出発点の選び方に依存しない

`z` と `s` を固定し、出発点を帰納的集合 `I` から別の帰納的集合 `K` に替えます。共通部分を取る候補が変わると、できあがる ω も変わるでしょうか。

```lean
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I = TextII.omegaOf z s K := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`I` から作った ω は、第19問によりどの帰納的集合にも含まれます。`K` から作った ω も第15問により帰納的なので、一方の包含が従います。`I` と `K` を交換すれば逆の包含も得られ、二つの ω は一致します。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I = TextII.omegaOf z s K := by
  apply Set.Subset.antisymm
  apply TextII.omegaSubsetAny z s I _ hI
  exact TextII.omegaInductive z s K
  apply TextII.omegaSubsetAny z s K _ hK
  exact TextII.omegaInductive z s I
```

</details>

### 紙で考える課題

`U = ℤ`、`z = 0`、`s(n) = n + 1` とします。`ℤ` 全体と `{n ∈ ℤ | n ≥ −3}` がともに帰納的であることを確かめましょう。第19・20問を使って、どの帰納的集合から始めても ω が非負整数全体になる理由を両方の包含から説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

**どちらの出発点でも、残るのは 0 と正の整数です。**

整数全体を $I$、$-3$ 以上の整数全体を $K$ とします。どちらも 0 を含みます。整数に 1 を加えた値は整数です。また、$n\ge -3$ なら $n+1\ge -2\ge -3$ です。したがって $I$ と $K$ はともに帰納的で、第20問から $\omega_I=\omega_K$ が従います。

![整数全体とマイナス3以上の整数の二つの出発点を比べた図。どちらで共通部分を取っても、残るのは0以上の整数です。](world25-omega.svg)

**共通部分がどの集合になるか**を確かめます。$J$ を任意の帰納的集合とし、$N=\{n\in\mathbb Z\mid n\ge 0\}$ と置きます。

1. **$\omega_J\subseteq N$**　$N$ は 0 を含み、1 を加えても負にならないので帰納的です。第19問で比較する相手を $N$ にすると、この包含が得られます。$N\subseteq J$ を先に示す必要はありません。
2. **$N\subseteq\omega_J$**　第13問で $0\in\omega_J$ です。第14問で 1 を加えても $\omega_J$ に残ります。したがって 0 から何回進んでも $\omega_J$ に入ります。どの非負整数もそのように得られるので、逆の包含も成り立ちます。

よって $\omega_J=N$ です。例えば $-1$ は $I$ と $K$ の両方に入りますが、$N$ には入りません。二つの出発点の共通部分 $I\cap K$ と、各出発点の中の**すべての帰納的部分集合**の共通部分を区別しましょう。

補足教材の `omegaInteger` では、二つ目の包含を既存の自然数から整数への埋め込みで確かめます。この例ではすでにある整数と自然数を使っています。第24問で証明する抽象的な帰納法を先に仮定する必要はありません。

</details>

## 第21問　ω の帰納的部分集合は ω に等しい

ω からいくつかの元を取り除いても、0 が残り、後者に関する閉性も保てるでしょうか。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hI : TextII.IsInductiveSet z s I) (hSub : A ⊆ TextII.omegaOf z s I) (hA : TextII.IsInductiveSet z s A) : A = TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`A ⊆ ω` が帰納的なら、最小性から `ω ⊆ A` です。よって `A = ω` となります。これが数学的帰納法を集合の言葉で書いた形です。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hI : TextII.IsInductiveSet z s I) (hSub : A ⊆ TextII.omegaOf z s I) (hA : TextII.IsInductiveSet z s A) : A = TextII.omegaOf z s I := by
  apply Set.Subset.antisymm
  exact hSub
  exact TextII.omegaSubsetAny z s I A hI hA
```

</details>

## 第22問　性質 P を満たす ω の元を集める

第21問を使って「ω のすべての元で `P` が成り立つ」と証明したいとします。`P` を満たす元だけを集めた集合はどこに含まれますか。

`TextII.omegaPredicate z s I P` は `{n | n ∈ TextII.omegaOf z s I ∧ P n}` のことです。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) : TextII.omegaPredicate z s I P ⊆ TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`P` で絞った集合への所属は、ω への所属と `P n` の組です。第一成分から包含が得られました。ここでは `P` の具体的な内容は使いません。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) : TextII.omegaPredicate z s I P ⊆ TextII.omegaOf z s I := by
  intro n hn
  exact hn.1
```

</details>

## 第23問　基底と帰納段階から集合の帰納性へ

第22問の集合が帰納的になるには、`P` にどんな条件が必要でしょうか。`h0` を基底、`hStep` を帰納段階と呼びます。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : TextII.IsInductiveSet z s (TextII.omegaPredicate z s I P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
0 は ω に属し、基底によって `P` を満たします。`n` が ω に属し `P n` を満たすなら、後者も ω に属し、帰納段階によって `P (s n)` が従います。したがって絞った集合は帰納的です。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : TextII.IsInductiveSet z s (TextII.omegaPredicate z s I P) := by
  constructor
  exact ⟨TextII.omegaZero z s I, h0⟩
  intro n hn
  exact ⟨TextII.omegaSucc z s I n hn.1, hStep n hn.1 hn.2⟩
```

</details>

## 第24問　ω の最小性から数学的帰納法を導く

基底と帰納段階を確かめるだけで、なぜすべての `n ∈ ω` について `P n` が言えるのでしょうか。第21〜23問をつなげて説明しましょう。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : ∀ n ∈ TextII.omegaOf z s I, P n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`P` を満たす ω の元を集めた集合は、ω の帰納的部分集合です。第21問によりそれは ω と一致します。したがって、どの `n ∈ ω` も `P n` を満たします。帰納法の根拠はここでは ω の最小性です。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : ∀ n ∈ TextII.omegaOf z s I, P n := by
  have hsub := TextII.omegaPredicateSubset z s I P
  have hind := TextII.omegaPredicateInductive z s I P h0 hStep
  have heq := TextII.omegaInductionSet z s I _ hI hsub hind
  intro n hn
  rw [← heq] at hn
  exact hn.2
```

</details>

## 第25問　帰納法の基底で 0 の元を調べる

自然数の元も自然数になるでしょうか。第24問の帰納法を使うために、まず `n = z` のとき「`n` の元はすべて ω に属する」と言える理由を考えます。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hz : TextII.EmptySpec E z) : ∀ x : U, E x z → x ∈ TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`x` が 0 の元だと仮定します。これは `hz` が表す空性に反します。したがって 0 の元でありながら ω に入らない対象はなく、求める含意が成り立ちます。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hz : TextII.EmptySpec E z) : ∀ x : U, E x z → x ∈ TextII.omegaOf z s I := by
  intro x hx
  exact False.elim (hz x hx)
```

</details>

## 第26問　帰納段階で後者の元を調べる

`n ∈ ω` とし、`n` の元はすべて ω に属すると仮定します。`s n` に加わる元には、この帰納法の仮定をそのまま使えるでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hs : TextII.SuccMapSpec E s) (n : U) (hn : n ∈ TextII.omegaOf z s I) (ih : ∀ x : U, E x n → x ∈ TextII.omegaOf z s I) : ∀ x : U, E x (s n) → x ∈ TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`x` が `s n` に属するとします。`x` がもともと `n` の元なら、帰納法の仮定で ω に入ります。`x = n` なら、`n ∈ ω` から同じ結論が得られます。これで後者の元をすべて調べました。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hs : TextII.SuccMapSpec E s) (n : U) (hn : n ∈ TextII.omegaOf z s I) (ih : ∀ x : U, E x n → x ∈ TextII.omegaOf z s I) : ∀ x : U, E x (s n) → x ∈ TextII.omegaOf z s I := by
  intro x hx
  rcases (hs n x).mp hx with hm | heq
  exact ih x hm
  rw [heq]
  exact hn
```

</details>

## 第27問　自然数の元は自然数

第24問の帰納原理に、第25・26問の二つの証明をどう渡しますか。帰納するのは、元 `x` を含む側の自然数 `n` です。

`fun n => ∀ x : U, E x n → x ∈ TextII.omegaOf z s I` は、各 `n` に「その元はすべて ω に属する」という命題を対応させます。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) : ∀ n ∈ TextII.omegaOf z s I, ∀ x : U, E x n → x ∈ TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
0 には元がないので、基底は第25問のとおりです。`n` の元がすべて ω に入れば、`s n` で加わる `n` 自身も ω に入るので、第26問の帰納段階が成り立ちます。第24問により、どの自然数についてもその元は自然数です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) : ∀ n ∈ TextII.omegaOf z s I, ∀ x : U, E x n → x ∈ TextII.omegaOf z s I := by
  apply TextII.omegaInduction z s I hI (fun n => ∀ x : U, E x n → x ∈ TextII.omegaOf z s I)
  exact TextII.omegaMembersBase E z s I hz
  exact TextII.omegaMembersStep E z s I hs
```

</details>

## 第28問　1 からの帰納法に向けて 0 を補う

1 から始めたいときにも、第21問の 0 からの議論を使えますか。まず、正の部分の中の集合 `A` に 0 を加えてみます。

`TextII.positivePart z s I` は ω から `z` を除いた集合、`TextII.adjoinZero z A` は `A` に `z` を加えた集合です。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) : TextII.adjoinZero z A ⊆ TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`A` の元は正の部分に属するので、もともと ω に入ります。追加した 0 も第13問から ω に入ります。したがって 0 を補った集合も ω の部分集合です。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) : TextII.adjoinZero z A ⊆ TextII.omegaOf z s I := by
  intro x hx
  rcases hx with ha | heq
  exact (hSub ha).1
  rw [heq]
  exact TextII.omegaZero z s I
```

</details>

## 第29問　0 を補った集合の帰納性

`A` が 1 を含み、後者で閉じているとします。第28問で補った 0 から後者に進むとき、どの仮定が役に立ちますか。

```lean
example {U : Type*} (z : U) (s : U → U) (A : Set U) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : TextII.IsInductiveSet z s (TextII.adjoinZero z A) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
0 は追加した元です。`A` の元から出発すれば閉性によりその後者は `A` に入ります。0 から出発すればその後者は 1 なので、`h1` によりやはり `A` に入ります。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (A : Set U) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : TextII.IsInductiveSet z s (TextII.adjoinZero z A) := by
  constructor
  exact Or.inr rfl
  intro n hn
  rcases hn with ha | heq
  exact Or.inl (hStep n ha)
  rw [heq]
  exact Or.inl h1
```

</details>

## 第30問　1 から始まる数学的帰納法

第28・29問を合わせると、`A` に 0 を補った集合は ω の帰納的部分集合です。そこから 0 を除くと何が残りますか。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : A = TextII.positivePart z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`A` に 0 を加えると、第28問により ω の部分集合で、第29問により帰納的です。第21問から、この集合は ω と一致します。正の部分の元は追加した 0 とは異なるので、必ず `A` に入ります。逆の包含は仮定のとおりですから、`A` は正の部分全体です。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : A = TextII.positivePart z s I := by
  have hsub := TextII.adjoinZeroSubset z s I A hSub
  have hind := TextII.adjoinZeroInductive z s A h1 hStep
  have heq := TextII.omegaInductionSet z s I _ hI hsub hind
  apply Set.Subset.antisymm
  exact hSub
  intro x hx
  have hxO : x ∈ TextII.omegaOf z s I := hx.1
  rw [← heq] at hxO
  rcases hxO with ha | hz
  exact ha
  exact False.elim (hx.2 hz)
```

</details>

## 第31問　自然数のモデルで 0 の空性を確かめる

第7問の表で見た所属と大小の対応を、Lean の `ℕ` で試しましょう。`TextII.natMem m n` を `m < n` と定めると、0 に入る自然数はあるでしょうか。

```lean
example : TextII.EmptySpec TextII.natMem 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`TextII.natMem x 0` は `x < 0` を意味します。これを満たす自然数はないため、0 はこのモデルで `TextII.EmptySpec` を満たします。

### Lean での証明

```lean
example : TextII.EmptySpec TextII.natMem 0 := by
  intro x hx
  change x < 0 at hx
  omega
```

</details>

## 第32問　自然数のモデルで後者の所属条件を確かめる

第31問の読み方で、`Nat.succ x` の元はどう表されるでしょうか。`x` より小さい自然数に、ちょうど `x` が加わることを確かめます。

```lean
example : TextII.SuccMapSpec TextII.natMem Nat.succ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自然数では `y < x + 1` と `y ≤ x` が同値です。後者は `y < x ∨ y = x` と書けるので、`Nat.succ` は第1問の後者の所属条件を満たします。

### Lean での証明

```lean
example : TextII.SuccMapSpec TextII.natMem Nat.succ := by
  intro x y
  change y < Nat.succ x ↔ y < x ∨ y = x
  omega
```

</details>

## 第33問　Peano の性質を示す　後者は 0 にならない

第31・32問のモデルから、一般の所属関係 `E` に戻ります。0 と後者を区別するには、それぞれにどんな元があるかを比べればよいでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : s x ≠ z := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どの `x` も `s x` に属します。もし `s x = z` なら `x` が `z` に属することになり、空性に反します。したがって後者は 0 になりません。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : s x ≠ z := by
  intro h
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  rw [h] at hx
  exact hz x hx
```

</details>

## 第34問　後者が等しく元が異なるときの所属

`s x = s y` なのに `x ≠ y` だと仮定します。`x` が `s y` に入る理由として、何が残るでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (h : s x = s y) (hne : x ≠ y) : E x y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第1問より `x` は `s x` に入ります。後者が等しいので `x` は `s y` にも入ります。後者の所属条件から `E x y` または `x = y` ですが、等しい場合は仮定に反します。よって `E x y` が成り立ちます。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (h : s x = s y) (hne : x ≠ y) : E x y := by
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  rw [h] at hx
  rcases (hs y x).mp hx with hm | heq
  exact hm
  exact False.elim (hne heq)
```

</details>

## 第35問　Peano の性質を示す　後者写像は単射

第34問で `x` と `y` の役割を交換すると、二つの対象が互いに属し合います。このような二元循環を禁じれば、後者から元を一意に復元できるでしょうか。

`Ne.symm hn` は `hn : x ≠ y` の向きを反転して `y ≠ x` を与えます。

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hCycle : ∀ x y : U, ¬ (E x y ∧ E y x)) : Function.Injective s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一般の型 `U` で `x = y` を得るため、`by_contra` で排中律を使いました。異なると仮定すると、第34問を二方向に使って `E x y` と `E y x` を得ます。これは `hCycle` に反するので、後者が等しければもとの対象も等しくなります。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hCycle : ∀ x y : U, ¬ (E x y ∧ E y x)) : Function.Injective s := by
  intro x y h
  by_contra hn
  have hxy : E x y := TextII.succEqualMem E s hs x y h hn
  have hyx : E y x := TextII.succEqualMem E s hs y x h.symm (Ne.symm hn)
  exact hCycle x y ⟨hxy, hyx⟩
```

補足教材の `#print axioms` では、`TextII.omegaInduction` の依存先に `Classical.choice` は現れず、`TextII.setSuccInjective` には現れます。後者では任意の型で等号の判定を仮定せず、古典論理の背理法を使いました。この出力は Lean での証明の依存先を表します。

</details>

## 第36問　対の公理と正則性から後者の単射性へ

第35問で仮定した二元循環の禁止は、どこから得られるでしょうか。第23回第28問では二つの対象を一つの対に集め、正則性を使いました。

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : Function.Injective s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第23回第28問で、対の公理と正則性公理から二元循環が起きないことを導きました。それを第35問に渡せば後者の単射性が従います。正則性を使うのは循環を排除するところです。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : Function.Injective s := by
  apply TextII.setSuccInjective E s hs
  intro x y
  exact TextII.noTwoCycle E hPair hFound x y
```

</details>

## 第37問　自然数のモデルで後者が 0 にならないことを示す

第33問の一般論を `ℕ` に適用しましょう。第31・32問は、空性と後者の条件のどちらをそれぞれ保証していましたか。

```lean
example (n : ℕ) : Nat.succ n ≠ 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第31問で 0 の空性、第32問で `Nat.succ` の所属条件を確かめました。第33問にこの二つを渡すと、どの自然数の後者も 0 とは異なることが分かります。

### Lean での証明

```lean
example (n : ℕ) : Nat.succ n ≠ 0 := by
  exact TextII.succNotZero TextII.natMem 0 Nat.succ TextII.natEmpty TextII.natSuccessor n
```

</details>

## 第38問　自然数のモデルで後者の等号から元の等号へ

第37問に続いて、今度は第35問を自然数のモデルに適用します。`TextII.natMem` で二元循環があるとすると、どんな二つの不等式が同時に成り立ちますか。

第32問で後者の条件は確認済みです。今回は第17回の `TextII.succInjective` を使わず、順序の性質から循環を排除しましょう。

```lean
example (m n : ℕ) (h : Nat.succ m = Nat.succ n) : m = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`x < y` と `y < x` は両立しないので、この所属関係に二元循環はありません。第32問の後者の条件とともに第35問へ渡すと `Nat.succ` の単射性が得られ、`m = n` が従います。第36問の対と正則性の代わりに、このモデルの順序を使いました。

### Lean での証明

```lean
example (m n : ℕ) (h : Nat.succ m = Nat.succ n) : m = n := by
  have hc : ∀ x y : ℕ, ¬ (TextII.natMem x y ∧ TextII.natMem y x) := by intro x y hxy; change x < y ∧ y < x at hxy; omega
  exact TextII.setSuccInjective TextII.natMem Nat.succ TextII.natSuccessor hc h
```

ゲームの入力例では `have` の内側を一行に書き、`;` で次の手に進みます。`intro` で二元と循環の仮定を取り、`change` で仮定を `x < y ∧ y < x` に直し、`omega` で矛盾を示します。補足教材の `noNatCycle` でも同じ証明を確認できます。

</details>

## 第39問　再帰による加法で 0 を加える

後者を繰り返すだけで加法を定められるでしょうか。Lean の `ℕ` 上で、`TextII.addRec n k` を「`n` から始めて後者を `k` 回取る」と定めます。0 回なら何が残りますか。

```lean
example (n : ℕ) : TextII.addRec n 0 = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一度も後者を取らないので、出発点 `n` がそのまま残ります。`TextII.addRec n 0 = n` が再帰の初期値を定める規則です。

### Lean での証明

```lean
example (n : ℕ) : TextII.addRec n 0 = n := by
  rfl
```

</details>

## 第40問　再帰による加法で後者を加える

第39問から後者を取る回数を一つ増やすと、計算結果にはどの操作が加わりますか。

```lean
example (n k : ℕ) : TextII.addRec n (Nat.succ k) = Nat.succ (TextII.addRec n k) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`k + 1` 回進むには、`k` 回進んだ結果の後者を取ります。`TextII.addRecSucc` は、第二引数に付いた `Nat.succ` を計算結果の外側に移す規則です。

### Lean での証明

```lean
example (n k : ℕ) : TextII.addRec n (Nat.succ k) = Nat.succ (TextII.addRec n k) := by
  rfl
```

</details>

## 第41問　再帰規則だけで 2 + 2 = 4 を計算する

第39・40問の規則を、第二引数が 2 のところからどの順番で使いますか。

ここでは `rfl`、`decide`、`norm_num`、`omega`、`simp` を使わずに、`rw` のリストに再帰規則を使う順に並べてください。

```lean
example : TextII.addRec 2 2 = 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
2 に 2 を加えた数は、2 に 1 を加えた数の後者です。さらに、2 に 1 を加えた数は、2 に 0 を加えた数の後者です。0 を加えると 2 に戻るので、その後者を二度取って 4 を得ます。

### Lean での証明

```lean
example : TextII.addRec 2 2 = 4 := by
  rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]
```

</details>

## 第42問　再帰による加法と通常の加法の一致を 0 で確かめる

第41問で調べた計算は、いつでも通常の加法と一致するでしょうか。まず、第一引数を任意の `n` にしたまま、第二引数を 0 とします。

```lean
example (n : ℕ) : TextII.addRec n 0 = n + 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
再帰の初期値と通常の加法の `Nat.add_zero` を使うと、どちらも同じ `n` になります。これで第二引数に関する帰納法の基底が得られました。

### Lean での証明

```lean
example (n : ℕ) : TextII.addRec n 0 = n + 0 := by
  rw [TextII.addRecZero, Nat.add_zero]
```

</details>

## 第43問　加法の一致を一つ先に進める

第二引数が `k` のとき二つの加法が一致するとします。後者を取る回数が一つ増えても、同じ仮定を使える形に直せますか。

```lean
example (n k : ℕ) (ih : TextII.addRec n k = n + k) : TextII.addRec n (Nat.succ k) = n + Nat.succ k := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`TextII.addRecSucc` と `Nat.add_succ` で、両辺がそれぞれ一つ手前の計算結果の後者になります。内側に帰納法の仮定を使えば両辺が一致します。

### Lean での証明

```lean
example (n k : ℕ) (ih : TextII.addRec n k = n + k) : TextII.addRec n (Nat.succ k) = n + Nat.succ k := by
  rw [TextII.addRecSucc, Nat.add_succ, ih]
```

</details>

## 第44問　再帰で定めた加法は通常の加法と一致する

第42問の基底と第43問の帰納段階をつなぎます。`n` と `k` のどちらについて帰納すれば、再帰規則と同じ向きに進めますか。

第24問では、集合 ω の元に対する帰納法を最小性から導きました。ここで扱うのは Lean の `ℕ` なので、第17回第16問で使った `TextII.natInduction` を適用します。

```lean
example (n k : ℕ) : TextII.addRec n k = n + k := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第一引数 `n` を固定して、第二引数 `k` について帰納します。`k = 0` のときは第42問で両辺が `n` になります。`k` での一致を仮定すると、第43問によりその後者でも一致します。したがって、すべての自然数 `n, k` について `TextII.addRec n k = n + k` が成り立ちます。

### Lean での証明

```lean
example (n k : ℕ) : TextII.addRec n k = n + k := by
  revert k
  apply TextII.natInduction
  exact TextII.addRecEqZero n
  exact TextII.addRecEqStep n
```

### 第25回のまとめ

#### 空集合から後者へ

0 を空集合とし、`n` に `n` 自身を元として加えた集合を後者 `s(n) = n ∪ {n}` としました。こうして `1 = {0}`、`2 = {0, 1}`、`3 = {0, 1, 2}` が得られます。`1 ∈ 2` では 1 自身に、`1 ⊆ 2` では 1 の元に注目しました。

#### 最小の帰納的集合 ω

0 を含み後者で閉じた集合 `I` の中で、帰納的な部分集合すべての共通部分を取りました。この ω も帰納的です。任意の帰納的集合 `K` に対し `I ∩ K` が候補になるので、ω は `K` に含まれます。したがって初期元と後者を固定すれば、どの帰納的集合から始めても同じ ω が得られます。

#### 最小性から帰納法へ

ω のうち性質 `P` を満たす元を集めます。基底と帰納段階がそろえば、この集合は帰納的なので、最小性から ω を尽くします。これが第24問の帰納法です。第27問では自然数の元も自然数だと示し、第30問では 0 を補う工夫で 1 からの帰納法を得ました。

#### Peano の性質と正則性

後者には必ず元があるので 0 にはなりません。異なる二元の後者が等しければ、二元は互いに属し合います。第35問は一般の型で `by_contra` による背理法に排中律を使い、こうした循環が起きなければ後者は単射だと示しました。第36問では対の公理と正則性公理から、第38問では自然数の `<` の性質から、循環を排除しました。

#### 値を定める再帰と性質を示す帰納法

再帰では初期値と次の値の作り方を指定します。`TextII.addRec n k` では `n` から始めて後者を `k` 回取ります。第44問では Lean の `ℕ` についての帰納法で、この計算が通常の加法といつも一致することを証明しました。

[第26回「整数・有理数・実数の構成」](world26.md) では、自然数の組から整数を作ります。第15回と第20回も前提です。

</details>

### 紙で考える課題

第39・40問の規則だけで `TextII.addRec 3 2` を計算しましょう。次に、通常の加法との一致を使わずに `TextII.addRec 0 k = k` を `k` についての帰納法で証明してください。第一引数の 0 と第二引数の 0 は、どこで役割が違いますか。

<details>
<summary>紙の課題の解答例を開く</summary>

**第二引数を一つ減らすたびに、計算結果の外に後者を一つ付けます。**

$F(n,k)$ を `TextII.addRec n k`、$s$ を `Nat.succ` と書きます。第39問は $F(n,0)=n$、第40問は $F(n,s(k))=s(F(n,k))$ です。

| 計算 | 使った規則 |
| --- | --- |
| $F(3,2)=s(F(3,1))$ | 第40問で 2 を 1 の後者と見ます。 |
| $s(F(3,1))=s(s(F(3,0)))$ | 第40問で 1 を 0 の後者と見ます。 |
| $s(s(F(3,0)))=s(s(3))=5$ | 第39問で初期値に戻り、3 の後者を二度取ります。 |

次に $F(0,k)=k$ を $k$ についての帰納法で示します。

- **基底**　$k=0$ では第39問の $n$ に 0 を代入して $F(0,0)=0$ です。
- **帰納段階**　$F(0,k)=k$ と仮定します。第40問と帰納法の仮定から $F(0,s(k))=s(F(0,k))=s(k)$ です。

これで任意の $k$ について $F(0,k)=k$ が示せました。第二引数の 0 は再帰が止まる条件です。第一引数の 0 は出発点を指定するだけなので、$k$ 回進んだ結果については証明が要ります。補足教材の `zeroLeft` は、通常の加法との一致を使わずにこの性質を示しています。

</details>
