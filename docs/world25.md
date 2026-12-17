# 第25回　自然数を集合から作る

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全44問。最小の帰納的集合から数学的帰納法を導くことが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World25Supplement.lean)

## 第1問　集合自身は後者に属する

前のワールドの `SuccessorSpec` は一つの後者の条件です。`SuccMapSpec` はそれを全入力に要求します。E は抽象的な所属関係です。

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x : U) : E x (s x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
集合 x の後者は、もとの元に x 自身を加えた集合です。したがって x は自分の後者の元になります。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x : U) : E x (s x) := by
  apply (hs x x).mpr
  right
  rfl
```

</details>

## 第2問　元の集合の元は後者にも属する

空集合を 0 とし、集合 n に n 自身を新しい元として加えたものを後者 s(n) とします。所属と包含では、証明する条件がどう変わるでしょうか。

後者の所属条件に帰着します。

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (hy : E y x) : E y (s x) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
後者を作る際にもとの元は失われません。各元が後者にも入ることから、元の集合は後者の部分集合になると分かります。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (hy : E y x) : E y (s x) := by
  apply (hs x y).mpr
  left
  exact hy
```

</details>

## 第3問　1 の唯一の元は0

0 は空集合、1 は空集合を唯一の元として持つ集合です。存在を仮定した z と s を使って所属条件を証明します。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.oneOf z s) ↔ x = z := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
0 には元がありません。その後者である 1 を作るときに加わる 0 自身が、1 の唯一の元です。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.oneOf z s) ↔ x = z := by
  change E x (s z) ↔ x = z
  rw [hs z x]
  have hn : ¬ E x z := hz x
  simp [hn]
```

</details>

## 第4問　2 の元は0と1

空集合を 0 とし、集合 n に n 自身を新しい元として加えたものを後者 s(n) とします。所属と包含では、証明する条件がどう変わるでしょうか。

式を整理して `E x (s (TextII.oneOf z s)) ↔ x = z ∨ x = TextII.oneOf z s` という形で考えてみましょう。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.twoOf z s) ↔ x = z ∨ x = TextII.oneOf z s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1 がすでに持つ元 0 に、1 自身を加えたものが 2 です。したがって 2 に属することは 0 または 1 に等しいことです。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.twoOf z s) ↔ x = z ∨ x = TextII.oneOf z s := by
  change E x (s (TextII.oneOf z s)) ↔ _
  rw [hs (TextII.oneOf z s) x]
  rw [TextII.memOne E z s hz hs x]
```

</details>

## 第5問　3 の元は0、1、2

空集合を 0 とし、集合 n に n 自身を新しい元として加えたものを後者 s(n) とします。所属と包含では、証明する条件がどう変わるでしょうか。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.threeOf z s) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
3 は 2 に 2 自身を加えた後者である。したがって 3 の元であるための必要十分条件は、2 の元であるか 2 そのものに等しいことである。2 の元は 0 と 1 なので三つの候補を得る。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.threeOf z s) ↔ (x = z ∨ x = TextII.oneOf z s) ∨ x = TextII.twoOf z s := by
  change E x (s (TextII.twoOf z s)) ↔ _
  rw [hs (TextII.twoOf z s) x]
  rw [TextII.memTwo E z s hz hs x]
```

</details>

## 第6問　1 は2の元

空集合を 0 とし、集合 n に n 自身を新しい元として加えたものを後者 s(n) とします。所属と包含では、証明する条件がどう変わるでしょうか。

ここで示すのは `E (TextII.oneOf z s) (TextII.twoOf z s)` です。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : E (TextII.oneOf z s) (TextII.twoOf z s) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
2 は 1 の後者である。後者を作るときにはもとの集合を一つの元として加えるので、1 は必ず 2 に属する。ここでは 1 そのものの所属を調べた。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : E (TextII.oneOf z s) (TextII.twoOf z s) := by
  exact TextII.selfMemSucc E s hs (TextII.oneOf z s)
```

</details>

## 第7問　1 は2の部分集合

空集合を 0 とし、集合 n に n 自身を新しい元として加えたものを後者 s(n) とします。所属と包含では、証明する条件がどう変わるでしょうか。

ここで示すのは `TextII.ObjectSubset E (TextII.oneOf z s) (TextII.twoOf z s)` です。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : TextII.ObjectSubset E (TextII.oneOf z s) (TextII.twoOf z s) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
1 の任意の元を取ると、それは 0 である。0 は 2 の元でもあるから、1 のどの元も 2 に属する。これが 1 が 2 の部分集合であることの意味である。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : TextII.ObjectSubset E (TextII.oneOf z s) (TextII.twoOf z s) := by
  intro x hx
  exact TextII.memSuccOfMem E s hs (TextII.oneOf z s) x hx
```

</details>

## 第8問　帰納的集合は1と2を含む

ここからは対象同士の所属 E と通常の Lean の部分集合への所属を区別します。I は `Set U` です。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : s z ∈ I ∧ s (s z) ∈ I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
帰納的集合は 0 を含み、元の後者も含みます。閉性を一回使うと 1、もう一回使うと 2 が得られます。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : s z ∈ I ∧ s (s z) ∈ I := by
  have h0 : z ∈ I := hI.1
  have h1 : s z ∈ I := hI.2 z h0
  have h2 : s (s z) ∈ I := hI.2 (s z) h1
  exact ⟨h1, h2⟩
```

</details>

## 第9問　3 は0、1、2のどれでもない

0、1、2 は3に属します。3 がそのいずれかなら自己所属が生じます。正則性公理の帰結を仮定します。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : TextII.threeOf z s ∉ ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
0、1、2 はいずれも 3 の元です。もし 3 がそのいずれかに等しければ 3 は自分自身の元となり、自己所属を禁じる仮定に反します。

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

## 第10問　0、1、2だけの集合は帰納的でない

帰納的な集合は 0 を含み、ある元を含めばその後者も含みます。最初の数個だけを集めた集合に、この規則を適用してみましょう。

途中で `TextII.twoOf z s ∈ {z, TextII.oneOf z s, TextII.twoOf z s}` が分かると、どの条件に使えるでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (hNo : ∀ x : U, ¬ E x x) : ¬ TextII.IsInductiveSet z s ({z, TextII.oneOf z s, TextII.twoOf z s} : Set U) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
この集合が帰納的なら、2 を含むのでその後者 3 も含む。しかし 0, 1, 2 はすべて 3 の元であり、3 がそのどれかに等しいと 3 が自分自身に属してしまう。自己所属を禁じる仮定に反する。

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

帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

ここで示すのは `I ∈ TextII.inductiveSubsets z s I` です。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : I ∈ TextII.inductiveSubsets z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
I は自分自身の部分集合であり、仮定から帰納的です。したがって共通部分を取る候補の族には I 自身が入っています。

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

帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

ω は I の帰納的部分集合全体の共通部分です。I が帰納的なら候補は非空です。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) : x ∈ TextII.omegaOf z s I ↔ ∀ J : Set U, J ⊆ I → TextII.IsInductiveSet z s J → x ∈ J := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
ω は I の帰納的部分集合すべての共通部分です。x がそこに入るには、どの候補 J を選んでも x ∈ J となることが必要十分です。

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

## 第13問　ω は0を含む

帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

ここで示すのは `z ∈ TextII.omegaOf z s I` です。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) : z ∈ TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
帰納的な候補はどれも 0 を含みます。すべてに共通する元である 0 は、それらの共通部分 ω にも属します。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) : z ∈ TextII.omegaOf z s I := by
  apply (TextII.memOmega z s I z).mpr
  intro J hJI hJ
  exact hJ.1
```

</details>

## 第14問　ω は後者について閉じている

帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

全候補に後者が属することを示します。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) (hx : x ∈ TextII.omegaOf z s I) : s x ∈ TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x が ω に入ればすべての候補に属します。各候補が後者を含むため、x の後者もすべてに共通し ω に入ります。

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

帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

ここで示すのは `TextII.IsInductiveSet z s (TextII.omegaOf z s I)` です。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) : TextII.IsInductiveSet z s (TextII.omegaOf z s I) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
0 が入ることと、後者を取っても外に出ないことを示せたので、共通部分として作った ω 自身が帰納的です。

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

帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : TextII.omegaOf z s I ⊆ I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
I 自身が共通部分を取る候補の一つです。ω の元はすべての候補に入るため、特に I にも入ります。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : TextII.omegaOf z s I ⊆ I := by
  intro x hx
  exact Set.mem_sInter.mp hx I (TextII.inductiveCandidate z s I hI)
```

</details>

## 第17問　帰納的集合の共通部分も帰納的

帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

ここで示すのは `TextII.IsInductiveSet z s (I ∩ K)` です。

```lean
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.IsInductiveSet z s (I ∩ K) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの帰納的集合にはともに 0 があります。両方にある元の後者もそれぞれに入るので、共通部分は帰納的です。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.IsInductiveSet z s (I ∩ K) := by
  constructor
  exact ⟨hI.1, hK.1⟩
  intro x hx
  exact ⟨hI.2 x hx.1, hK.2 x hx.2⟩
```

</details>

## 第18問　共通部分は左側の集合の部分集合

I と K の共通部分が I に含まれることを確認します。共通部分に入るという仮定から何が二つ分かるでしょうか。

```lean
example {U : Type*} (I K : Set U) : I ∩ K ⊆ I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
共通部分に属する任意の元は I にも K にも属する。その第一の条件を取り出せば I に入ることが分かる。したがって共通部分は I に含まれる。

### Lean での証明

```lean
example {U : Type*} (I K : Set U) : I ∩ K ⊆ I := by
  intro x hx
  exact hx.1
```

</details>

## 第19問　ω は任意の帰納的集合の部分集合

K は I の部分集合とは限りません。I と K の共通部分を候補として用いることが核心です。

```lean
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I ⊆ K := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
任意の帰納的集合 K に対して I と K の共通部分を取ると、I 内の帰納的な候補になります。ω はこの候補に含まれるので K にも含まれます。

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

## 第20問　ω は最初の帰納的集合の選び方に依存しない

帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

相互包含から集合の等号を示します。

```lean
example {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I = TextII.omegaOf z s K := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
I から作った ω は任意の帰納的集合に含まれます。K から作った ω 自身が帰納的なので、一方の包含が従います。I と K の役割を交換すれば逆の包含が従い、二つの集合は等しくなります。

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

## 第21問　最小性から集合の形の数学的帰納法

ここでは Lean の自然数の帰納法を使いません。最小の帰納的集合という性質から帰納原理そのものを導きます。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hI : TextII.IsInductiveSet z s I) (hSub : A ⊆ TextII.omegaOf z s I) (hA : TextII.IsInductiveSet z s A) : A = TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
A が ω の帰納的な部分集合なら、最小性から逆向きの包含 ω ⊆ A も成立します。したがって A は ω 全体に一致します。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hI : TextII.IsInductiveSet z s I) (hSub : A ⊆ TextII.omegaOf z s I) (hA : TextII.IsInductiveSet z s A) : A = TextII.omegaOf z s I := by
  apply Set.Subset.antisymm
  exact hSub
  exact TextII.omegaSubsetAny z s I A hI hA
```

</details>

## 第22問　性質 P を満たす ω の元を集める

性質 P の成り立つ自然数を集めます。基底と帰納段階を示せばこの集合が帰納的になるので、ω の最小性が使えます。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) : TextII.omegaPredicate z s I P ⊆ TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
ω の元のうち P を満たすものを集めます。この集合への所属には、自然数であることと P が真であることの二つの情報が含まれます。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) : TextII.omegaPredicate z s I P ⊆ TextII.omegaOf z s I := by
  intro n hn
  exact hn.1
```

</details>

## 第23問　基底段階と帰納段階から帰納的集合を作る

性質 P の成り立つ自然数を集めます。基底と帰納段階を示せばこの集合が帰納的になるので、ω の最小性が使えます。

ここで示すのは `TextII.IsInductiveSet z s (TextII.omegaPredicate z s I P)` です。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : TextII.IsInductiveSet z s (TextII.omegaPredicate z s I P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
基底段階は P を満たす集合に 0 が入ること、帰納段階はその集合が後者で閉じることです。二つを合わせると帰納的集合が得られます。

### Lean での証明

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : TextII.IsInductiveSet z s (TextII.omegaPredicate z s I P) := by
  constructor
  exact ⟨TextII.omegaZero z s I, h0⟩
  intro n hn
  exact ⟨TextII.omegaSucc z s I n hn.1, hStep n hn.1 hn.2⟩
```

</details>

## 第24問　数学的帰納法を最小性から導く

性質 P の成り立つ自然数を集めます。基底と帰納段階を示せばこの集合が帰納的になるので、ω の最小性が使えます。

分出に対応する部分集合を作り、その帰納性を証明して ω の最小性を利用します。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : ∀ n ∈ TextII.omegaOf z s I, P n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
P を満たす ω の元を集めた集合が帰納的なら、ω の最小性から ω の全要素がそこに入ります。これが性質についての数学的帰納法です。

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

## 第25問　0 の元はすべて ω に属する

自然数を集合として作ったので、その中の元がどこに属するかを考えられます。後者の元を、前からあった元と今回加えた元に分けて考えてください。

ここで示すのは `∀ (x : U), E x z → x ∈ TextII.omegaOf z s I` です。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hz : TextII.EmptySpec E z) : ∀ x : U, E x z → x ∈ TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
0 は空集合だからその元 x を仮定した時点で矛盾する。したがって 0 の元でありながら ω に属さない例はない。これで 0 について求める全称命題が成立する。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hz : TextII.EmptySpec E z) : ∀ x : U, E x z → x ∈ TextII.omegaOf z s I := by
  intro x hx
  exact False.elim (hz x hx)
```

</details>

## 第26問　後者の元も ω に属する

自然数を集合として作ったので、その中の元がどこに属するかを考えられます。後者の元を、前からあった元と今回加えた元に分けて考えてください。

元の集合の元か元の集合自身かに分けます。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hs : TextII.SuccMapSpec E s) (n : U) (hn : n ∈ TextII.omegaOf z s I) (ih : ∀ x : U, E x n → x ∈ TextII.omegaOf z s I) : ∀ x : U, E x (s n) → x ∈ TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
s(n) の元 x は、もともと n に入っていた元か、後から加えた n 自身のいずれかである。前者なら帰納法の仮定から x は ω に入る。後者なら n 自身が ω に入るという前提を使う。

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

通常の `Nat` に対する `induction` ではなく、先ほど最小性から導いた帰納原理を使います。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) : ∀ n ∈ TextII.omegaOf z s I, ∀ x : U, E x n → x ∈ TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
「その元はすべて ω に属する」という性質について帰納する。0 には元がなく、後者では元が一つ増えるだけで、その新しい元も自然数である。したがってすべての自然数がこの性質を持つ。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) : ∀ n ∈ TextII.omegaOf z s I, ∀ x : U, E x n → x ∈ TextII.omegaOf z s I := by
  apply TextII.omegaInduction z s I hI (fun n => ∀ x : U, E x n → x ∈ TextII.omegaOf z s I)
  exact TextII.omegaMembersBase E z s I hz
  exact TextII.omegaMembersStep E z s I hs
```

</details>

## 第28問　1からの帰納法：0を追加しても ω の部分集合

1 から始める帰納法を 0 から始める形に戻すため、考えている集合に 0 を一時的に加えます。最後に 0 が入っていないという条件を使います。

元の集合 A に属する場合と0の場合に分けます。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) : TextII.adjoinZero z A ⊆ TextII.omegaOf z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の部分から選んだ集合 A も、追加する 0 も ω の中にあります。したがって A に 0 を加えても ω の外には出ません。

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

## 第29問　1からの帰納法：0を追加した集合は帰納的

1 から始める帰納法を 0 から始める形に戻すため、考えている集合に 0 を一時的に加えます。最後に 0 が入っていないという条件を使います。

ここで示すのは `TextII.IsInductiveSet z s (TextII.adjoinZero z A)` です。

```lean
example {U : Type*} (z : U) (s : U → U) (A : Set U) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : TextII.IsInductiveSet z s (TextII.adjoinZero z A) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
追加した 0 の後者は仮定にある 1 です。A の元の後者は A に残るため、0 を加えた集合は帰納的になります。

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

## 第30問　1から始まる数学的帰納法

A に0を加えた集合が ω であることを示し、0を除いて A と正の部分の一致を証明します。

```lean
example {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) (A : Set U) (hSub : A ⊆ TextII.positivePart z s I) (h1 : s z ∈ A) (hStep : ∀ n ∈ A, s n ∈ A) : A = TextII.positivePart z s I := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
A に 0 を加える。0 の後者は仮定で A に入り、A の各元の後者も A に入るから、この集合は帰納的である。ω の部分集合でもあるので ω と一致する。両辺から 0 を除くと A は正の部分と一致する。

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

## 第31問　教材用モデル：0には元がない

`natMem` は既存の自然数の大小関係です。自然数を集合論から構成したモデルそのものではありません。

```lean
example : TextII.EmptySpec TextII.natMem 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
この模型では m が n に属することを m < n と読みます。0 未満の自然数は存在しないので、0 は空集合の役割を果たします。

### Lean での証明

```lean
example : TextII.EmptySpec TextII.natMem 0 := by
  intro x hx
  change x < 0 at hx
  omega
```

</details>

## 第32問　教材用モデル：後者の所属条件

後者の等式から元の等式を導きます。元が異なると仮定したまま、どちらの元も相手の後者に入るという条件を使ってみましょう。

式を整理して `y < x.succ ↔ y < x ∨ y = x` という形で考えてみましょう。

```lean
example : TextII.SuccMapSpec TextII.natMem Nat.succ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
m < n + 1 は m < n または m = n と同値です。これはもとの元に n 自身を加えて後者を作るという規則に一致します。

### Lean での証明

```lean
example : TextII.SuccMapSpec TextII.natMem Nat.succ := by
  intro x y
  change y < Nat.succ x ↔ y < x ∨ y = x
  omega
```

</details>

## 第33問　Peanoの性質：後者は0にならない

後者の等式から元の等式を導きます。元が異なると仮定したまま、どちらの元も相手の後者に入るという条件を使ってみましょう。

途中で `E x (s x)` が分かると、どの条件に使えるでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : s x ≠ z := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x の後者には必ず x が属します。一方 0 には元がないため、どの x の後者も 0 とは異なります。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : s x ≠ z := by
  intro h
  have hx : E x (s x) := TextII.selfMemSucc E s hs x
  rw [h] at hx
  exact hz x hx
```

</details>

## 第34問　後者が等しく元が異なるなら所属が成立する

後者が同じなら、x は自分の後者だけでなく y の後者にも属します。そこから x = y の場合を除くと何が残るでしょうか。

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x y : U) (h : s x = s y) (hne : x ≠ y) : E x y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x は s(x) の元であり、仮定より s(y) の元でもある。後者の定義から x は y の元であるか y 自身に等しい。後者の可能性は仮定で除かれるから、x は y の元である。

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

## 第35問　Peanoの性質：後者写像は単射

第17回の `succInjective` は `Nat.succ` の単射性でした。今回は抽象的な後者の単射性なので `setSuccInjective` と名付けます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hCycle : ∀ x y : U, ¬ (E x y ∧ E y x)) : Function.Injective s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
異なる二元の後者が等しければ、後者の所属条件から元の二元が互いに属し合います。二元循環を禁止する仮定に反するので元は一致します。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hCycle : ∀ x y : U, ¬ (E x y ∧ E y x)) : Function.Injective s := by
  classical
  intro x y h
  by_contra hn
  have hxy : E x y := TextII.succEqualMem E s hs x y h hn
  have hyx : E y x := TextII.succEqualMem E s hs y x h.symm (fun heq => hn heq.symm)
  exact hCycle x y ⟨hxy, hyx⟩
```

</details>

## 第36問　正則性公理から後者の単射性を得る

後者の等式から元の等式を導きます。元が異なると仮定したまま、どちらの元も相手の後者に入るという条件を使ってみましょう。

後者写像の単射性を二元循環の不存在に帰着します。

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : Function.Injective s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対の公理と正則性から二元循環を排除できます。これを後者の単射性の証明に使うと、循環の禁止を別に仮定する必要がなくなります。

### Lean での証明

```lean
example {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hPair : TextII.PairAxiom E) (hFound : TextII.FoundationAxiom E) : Function.Injective s := by
  apply TextII.setSuccInjective E s hs
  intro x y
  exact TextII.noTwoCycle E hPair hFound x y
```

</details>

## 第37問　通常の自然数：後者は0にならない

後者の等式から元の等式を導きます。元が異なると仮定したまま、どちらの元も相手の後者に入るという条件を使ってみましょう。

ここで示すのは `n.succ ≠ 0` です。

```lean
example (n : ℕ) : Nat.succ n ≠ 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
通常の自然数でも 0 は後続数として作れません。これは集合による模型で確かめた「後者は空でない」に対応します。

### Lean での証明

```lean
example (n : ℕ) : Nat.succ n ≠ 0 := by
  exact TextII.succNotZero TextII.natMem 0 Nat.succ TextII.natEmpty TextII.natSuccessor n
```

</details>

## 第38問　通常の自然数：後者の等号から元の等号

後者の等式から元の等式を導きます。元が異なると仮定したまま、どちらの元も相手の後者に入るという条件を使ってみましょう。

ここで示すのは `m = n` です。

```lean
example (m n : ℕ) (h : Nat.succ m = Nat.succ n) : m = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
後続数同士が等しければ元の自然数も等しくなります。後続を一回取る操作は異なる数を区別し続けます。

### Lean での証明

```lean
example (m n : ℕ) (h : Nat.succ m = Nat.succ n) : m = n := by
  exact TextII.succInjective h
```

</details>

## 第39問　再帰による加法：0を加える

`addRec` は第二引数について再帰します。0では最初の数を返し、後者では一つ小さい第二引数の結果に `Nat.succ` を適用します。

```lean
example (n : ℕ) : TextII.addRec n 0 = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
再帰的な加法では、右の引数が 0 のとき左の値をそのまま返します。この値が後続の計算の出発点です。

### Lean での証明

```lean
example (n : ℕ) : TextII.addRec n 0 = n := by
  rfl
```

</details>

## 第40問　再帰による加法：後者を加える

第二引数が 0 なら第一引数を返し、第二引数が一つ増えると答えも一つ増えるように加法を定めます。通常の加法との一致は第二引数に関して帰納します。

等号の両辺を定義どおりに計算して、どの段階で同じ式になるか確認しましょう。

```lean
example (n k : ℕ) : TextII.addRec n (Nat.succ k) = Nat.succ (TextII.addRec n k) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
右の引数が k の後続なら、まず k までの加法を計算し、その結果の後続を取ります。右の引数を一つ小さくして計算する規則です。

### Lean での証明

```lean
example (n k : ℕ) : TextII.addRec n (Nat.succ k) = Nat.succ (TextII.addRec n k) := by
  rfl
```

</details>

## 第41問　再帰規則だけで2+2=4

第二引数が 0 なら第一引数を返し、第二引数が一つ増えると答えも一つ増えるように加法を定めます。通常の加法との一致は第二引数に関して帰納します。

`norm_num` や `omega` に頼らず、加法の再帰規則を順に使って計算します。

```lean
example : TextII.addRec 2 2 = 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第二引数の後者を一つずつ外すと、2+2 は 2+1 の後者、2+1 は 2+0 の後者である。2+0 は 2 だから、後者を二度取って 4 を得る。

### Lean での証明

```lean
example : TextII.addRec 2 2 = 4 := by
  rw [TextII.addRecSucc, TextII.addRecSucc, TextII.addRecZero]
```

</details>

## 第42問　自作の加法と通常の加法：基底段階

第二引数が 0 なら第一引数を返し、第二引数が一つ増えると答えも一つ増えるように加法を定めます。通常の加法との一致は第二引数に関して帰納します。

ここで示すのは `TextII.addRec n 0 = n + 0` です。

```lean
example (n : ℕ) : TextII.addRec n 0 = n + 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
右の引数が 0 のとき、自作の加法も通常の加法も n を返します。同じ初期値を持つことが帰納法の基底です。

### Lean での証明

```lean
example (n : ℕ) : TextII.addRec n 0 = n + 0 := by
  rw [TextII.addRecZero, Nat.add_zero]
```

</details>

## 第43問　自作の加法と通常の加法：帰納段階

第二引数が 0 なら第一引数を返し、第二引数が一つ増えると答えも一つ増えるように加法を定めます。通常の加法との一致は第二引数に関して帰納します。

ここで示すのは `TextII.addRec n k.succ = n + k.succ` です。

```lean
example (n k : ℕ) (ih : TextII.addRec n k = n + k) : TextII.addRec n (Nat.succ k) = n + Nat.succ k := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
k までの結果が一致していれば、その後続も一致します。両方の加法が同じ再帰規則に従うので、等式を一つ先へ進められます。

### Lean での証明

```lean
example (n k : ℕ) (ih : TextII.addRec n k = n + k) : TextII.addRec n (Nat.succ k) = n + Nat.succ k := by
  rw [TextII.addRecSucc, Nat.add_succ, ih]
```

</details>

## 第44問　総仕上げ：自作の加法は通常の加法と一致する

第二引数が 0 なら第一引数を返し、第二引数が一つ増えると答えも一つ増えるように加法を定めます。通常の加法との一致は第二引数に関して帰納します。

再帰は関数の定義、数学的帰納法は命題の証明です。二つの加法の一致を帰納法で示します。

```lean
example (n k : ℕ) : TextII.addRec n k = n + k := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
加える数 k に関して帰納する。0 を加えると、どちらの定義も元の数を返す。k のときに両者が一致すれば、k+1 のときはともにその共通の値の後者になり、一致する。

### Lean での証明

```lean
example (n k : ℕ) : TextII.addRec n k = n + k := by
  revert k
  apply TextII.natInduction
  exact TextII.addRecEqZero n
  exact TextII.addRecEqStep n
```

</details>
