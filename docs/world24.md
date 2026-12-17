# 第24回　選択公理

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全42問。選択関数を作り、鎖の上界から極大元の存在を導くことが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World24Supplement.lean)

## 第1問　選択関数の条件

集合族 A は添字 i に集合 A i を対応させます。選択関数は各集合に属する元を一つ返します。

```lean
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ A i := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
選択関数 c は、どの添字 i に対しても、その場所の集合 A i の元を一つ返す関数です。選んだ値どうしが異なる必要はありません。

### Lean での証明

```lean
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ A i := by
  exact hc i
```

</details>

## 第2問　有限集合族から具体的に選ぶ

このゲームの簡略例に従い、二つの集合から具体的に1と3を選びます。一般の選択原理は必要ありません。

```lean
example : TextII.IsChoiceFunction TextII.sampleChoiceFamily TextII.sampleChoiceValue := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`false` に対しては {1, 4} から 1 を、`true` に対しては {2, 3, 5} から 3 を選びました。添字はこの二つで尽くされます。

### Lean での証明

```lean
example : TextII.IsChoiceFunction TextII.sampleChoiceFamily TextII.sampleChoiceValue := by
  intro i
  cases i
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]
  simp [TextII.sampleChoiceFamily, TextII.sampleChoiceValue]
```

</details>

## 第3問　空集合を含む族には選択関数がない

集合族 A に対する選択関数 c の条件は、すべての添字 i で c(i) ∈ A(i) となることです。空の集合が含まれる場合と、添字が一つもない場合を比べます。

途中で `c i ∈ A i` が分かると、どの条件に使えるでしょうか。

```lean
example {ι α : Type*} (A : ι → Set α) (i : ι) (h : A i = ∅) : ¬ ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
空集合が一つでもあれば、その添字で選択関数の値が空集合の元になってしまいます。ほかの集合に候補があっても補えません。

### Lean での証明

```lean
example {ι α : Type*} (A : ι → Set α) (i : ι) (h : A i = ∅) : ¬ ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  intro he
  rcases he with ⟨c, hc⟩
  have hi : c i ∈ A i := hc i
  rw [h] at hi
  exact hi
```

</details>

## 第4問　空の添字集合なら選択関数は存在する

空集合が族の中にある場合と、族自体が空の場合は異なります。後者では選択する添字が一つもありません。

```lean
example {α : Type*} (A : Empty → Set α) : ∃ c : Empty → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
添字が空なら、値を指定すべき場所が一つもありません。空の定義域からの関数は存在し、全添字での所属条件も自動的に成り立ちます。

### Lean での証明

```lean
example {α : Type*} (A : Empty → Set α) : ∃ c : Empty → α, TextII.IsChoiceFunction A c := by
  refine ⟨fun i => Empty.elim i, ?_⟩
  intro i
  exact Empty.elim i
```

</details>

## 第5問　一般の選択：選んだ元が条件を満たす

`chooseFrom` は `Classical.choose` によって存在命題から元を選ぶ非計算的な定義です。`choose_spec` はその性質の証明を返します。

```lean
example {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.chooseFrom A h) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各集合の非空性から選んだ値は、その集合に属します。この所属を添字ごとに使うことで、選択関数の条件を検証できます。

### Lean での証明

```lean
example {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.chooseFrom A h) := by
  intro i
  exact Classical.choose_spec (h i)
```

</details>

## 第6問　一般の選択関数の存在

集合族 A に対する選択関数 c の条件は、すべての添字 i で c(i) ∈ A(i) となることです。空の集合が含まれる場合と、添字が一つもない場合を比べます。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。

```lean
example {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各添字での非空性を使って元を一つずつ取り、添字を入力する関数にまとめます。個々の存在を一つの関数の存在に移すところが選択の役割です。

### Lean での証明

```lean
example {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  refine ⟨TextII.chooseFrom A h, ?_⟩
  exact TextII.chooseFromValid A h
```

</details>

## 第7問　選んだ元は集合族の和集合に属する

集合族 A に対する選択関数 c の条件は、すべての添字 i で c(i) ∈ A(i) となることです。空の集合が含まれる場合と、添字が一つもない場合を比べます。

和集合への所属を添字の存在に帰着します。

```lean
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ ⋃ j, A j := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
c i は A i の元なので、和集合への所属を示す添字として i 自身が使えます。選んだすべての元は同じ和集合に収まります。

### Lean での証明

```lean
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ ⋃ j, A j := by
  apply Set.mem_iUnion.mpr
  exact ⟨i, hc i⟩
```

</details>

## 第8問　終域を和集合に変更する

集合族 A に対する選択関数 c の条件は、すべての添字 i で c(i) ∈ A(i) となることです。空の集合が含まれる場合と、添字が一つもない場合を比べます。

ここで示すのは `↑(TextII.intoChoiceUnion A c hc i) ∈ A i` です。

```lean
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : (TextII.intoChoiceUnion A c hc i).val ∈ A i := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どの選択値も和集合に属することが分かれば、値にその所属証明を添えて終域を和集合に限定できます。

### Lean での証明

```lean
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : (TextII.intoChoiceUnion A c hc i).val ∈ A i := by
  exact hc i
```

</details>

## 第9問　有限選択：帰納法の基底段階

有限個の集合から一つずつ選びます。先頭の集合で選んだ元と、残りに帰納法の仮定を適用して得た関数を組み合わせます。

0 個の集合族と非空性の仮定を取ります。

```lean
example {α : Type*} : ∀ A : Fin 0 → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin 0 → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
集合の個数が 0 のとき、選ぶ場所はありません。空の添字からの写像がすでに選択関数で、これが有限選択の出発点です。

### Lean での証明

```lean
example {α : Type*} : ∀ A : Fin 0 → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin 0 → α, TextII.IsChoiceFunction A c := by
  intro A hA
  refine ⟨Fin.elim0, ?_⟩
  intro i
  exact Fin.elim0 i
```

</details>

## 第10問　有限選択：先頭と残りを組み合わせる

`Fin.cases x c` は0で x、`j.succ` で c j を返す写像です。添字に依存する証明目標も `Fin.cases` で場合分けできます。

```lean
example {α : Type*} (n : ℕ) (A : Fin (n + 1) → Set α) (x : α) (c : Fin n → α) (hx : x ∈ A 0) (hc : TextII.IsChoiceFunction (fun i => A i.succ) c) : TextII.IsChoiceFunction A (Fin.cases x c) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
添字 0 では先に選んだ x を返し、後続の添字では残りの族の選択関数を使います。この二つの場合で全添字を覆います。

### Lean での証明

```lean
example {α : Type*} (n : ℕ) (A : Fin (n + 1) → Set α) (x : α) (c : Fin n → α) (hx : x ∈ A 0) (hc : TextII.IsChoiceFunction (fun i => A i.succ) c) : TextII.IsChoiceFunction A (Fin.cases x c) := by
  intro i
  refine Fin.cases (motive := fun k => Fin.cases x c k ∈ A k) ?_ ?_ i
  rw [Fin.cases_zero]
  exact hx
  intro j
  rw [Fin.cases_succ]
  exact hc j
```

</details>

## 第11問　有限選択：帰納段階

有限個の集合から一つずつ選びます。先頭の集合で選んだ元と、残りに帰納法の仮定を適用して得た関数を組み合わせます。

n+1 個の非空集合の族を取ります。

```lean
example {α : Type*} (n : ℕ) (ih : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c) : ∀ A : Fin (n + 1) → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin (n + 1) → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
n + 1 個から一つを分け、残る n 個には帰納仮定を使います。先頭の選択と合わせれば n + 1 個すべての選択が完成します。

### Lean での証明

```lean
example {α : Type*} (n : ℕ) (ih : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c) : ∀ A : Fin (n + 1) → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin (n + 1) → α, TextII.IsChoiceFunction A c := by
  intro A hA
  rcases hA 0 with ⟨x, hx⟩
  rcases ih (fun i => A i.succ) (fun i => hA i.succ) with ⟨c, hc⟩
  refine ⟨Fin.cases x c, ?_⟩
  exact TextII.choiceConsValid n A x c hx hc
```

</details>

## 第12問　有限個の選択関数の存在：数学的帰納法

集合の個数に関する帰納法です。すべての集合族を量化したまま、`TextII.natInduction` を使います。

```lean
example {α : Type*} (n : ℕ) : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
集合が一つもなければ空の関数が条件を満たす。集合が一つ増えたら、その先頭の集合から元を一つ取り、残りには帰納法の仮定を使う。この二つをつなげばすべての集合から選べる。

### Lean での証明

```lean
example {α : Type*} (n : ℕ) : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c := by
  revert n
  apply TextII.natInduction
  exact TextII.finiteChoiceZero
  exact TextII.finiteChoiceStep
```

</details>

## 第13問　自然数の非空部分集合には最小元がある

`HasLeastMembers` は最小元の存在だけを表します。整列順序には全順序も必要です。自然数の通常の順序は全順序であり、この条件も満たします。Lean の `classical` の依存性と ZF 上の証明可能性は区別します。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example : TextII.HasLeastMembers (fun a b : ℕ => a ≤ b) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自然数の非空部分集合には最小元が存在します。複数の候補があっても、最小という条件で選ぶ元を一意に決められます。

### Lean での証明

```lean
example : TextII.HasLeastMembers (fun a b : ℕ => a ≤ b) := by
  classical
  intro S hS
  refine ⟨Nat.find hS, Nat.find_spec hS, ?_⟩
  intro x hx
  exact Nat.find_min' hS hx
```

</details>

## 第14問　明示的な選択：閉区間の中点

候補の中から一つを指定する規則が書ければ、その規則が本当に候補を返すことを確かめるだけで選択関数を作れます。

ここで示すのは `(a + b) / 2 ∈ Icc a b` です。

```lean
example (a b : ℝ) (h : a ≤ b) : (a + b) / 2 ∈ Set.Icc a b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
a ≤ b なら中点は a 以上 b 以下です。a = b の場合も同じ式が使えるので、閉区間の端点から一つの元を一様に選べます。

### Lean での証明

```lean
example (a b : ℝ) (h : a ≤ b) : (a + b) / 2 ∈ Set.Icc a b := by
  constructor
  linarith
  linarith
```

</details>

## 第15問　一般の選択を可算族に特殊化する

可算選択は一般の選択の特殊な場合です。第19ワールドで可算個の可算集合の和を扱ったときには、列挙写像を同時に選ぶ必要がありました。

```lean
example {α : Type*} (A : ℕ → Set α) (hA : ∀ n, (A n).Nonempty) : ∃ c : ℕ → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一般の選択原理で添字の型を自然数に指定すれば、可算個の非空集合から各一元を選ぶ関数が得られます。

### Lean での証明

```lean
example {α : Type*} (A : ℕ → Set α) (hA : ∀ n, (A n).Nonempty) : ∃ c : ℕ → α, TextII.IsChoiceFunction A c := by
  exact TextII.choiceExists A hA
```

</details>

## 第16問　隣接する自然数から小さい方を選ぶ

A_n は n と n+1 からなる集合です。明示的に n を選ぶので一般の選択原理は不要です。

```lean
example : TextII.IsChoiceFunction TextII.adjacentFamily (fun n => n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
n 番目の集合は n と n+1 からなる。どの n に対しても n 自身がこの集合に属するので、n をそのまま返す関数は選択関数の条件を満たす。

### Lean での証明

```lean
example : TextII.IsChoiceFunction TextII.adjacentFamily (fun n => n) := by
  intro n
  exact Set.mem_insert_iff.mpr (Or.inl rfl)
```

</details>

## 第17問　集合から添字が一意に決まる

候補の中から一つを指定する規則が書ければ、その規則が本当に候補を返すことを確かめるだけで選択関数を作れます。

途中で `n ∈ TextII.adjacentFamily n` が分かると、どの条件に使えるでしょうか。

```lean
example : Function.Injective TextII.adjacentFamily := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
n と m に対応する集合が等しいとする。n は m または m+1 に等しいから m ≤ n である。同様に m は n または n+1 に等しいから n ≤ m である。よって n = m となる。

### Lean での証明

```lean
example : Function.Injective TextII.adjacentFamily := by
  intro n m h
  have hn : n ∈ TextII.adjacentFamily n := TextII.adjacentChoice n
  have hm : m ∈ TextII.adjacentFamily m := TextII.adjacentChoice m
  rw [h] at hn
  rw [← h] at hm
  change n ∈ ({m, m + 1} : Set ℕ) at hn
  change m ∈ ({n, n + 1} : Set ℕ) at hm
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  omega
```

</details>

## 第18問　整数の通常の順序は整列順序でない

整列順序では空でないどの部分集合にも最小元があります。この条件を否定するには、どの候補よりもさらに小さい元を取れる部分集合を一つ探しましょう。

整数全体が非空なので最小元 m を得ます。

```lean
example : ¬ TextII.HasLeastMembers (fun a b : ℤ => a ≤ b) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
整数全体は空でない。最小の整数 m が存在すると仮定すれば、m−1 も整数なので m ≤ m−1 が必要になる。これは不可能だから、整数の通常の順序は整列順序ではない。

### Lean での証明

```lean
example : ¬ TextII.HasLeastMembers (fun a b : ℤ => a ≤ b) := by
  intro hw
  rcases hw (Set.univ : Set ℤ) ⟨0, Set.mem_univ 0⟩ with ⟨m, hm, hmin⟩
  have hle : m ≤ m - 1 := hmin (m - 1) (Set.mem_univ (m - 1))
  omega
```

</details>

## 第19問　最小元の候補を半分にする

整列順序では空でないどの部分集合にも最小元があります。この条件を否定するには、どの候補よりもさらに小さい元を取れる部分集合を一つ探しましょう。

ここで示すのは `m / 2 ∈ Ioc 0 1` です。

```lean
example (m : ℝ) (hm : m ∈ Set.Ioc (0 : ℝ) 1) : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
0 より大きく 1 以下の m を半分にすると、やはり正で 1 以下です。しかも m より小さいため、この区間では最小元の候補が必ず退けられます。

### Lean での証明

```lean
example (m : ℝ) (hm : m ∈ Set.Ioc (0 : ℝ) 1) : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  constructor
  linarith [hm.1]
  linarith [hm.2]
```

</details>

## 第20問　半開区間には最小元がない

整列順序では空でないどの部分集合にも最小元があります。この条件を否定するには、どの候補よりもさらに小さい元を取れる部分集合を一つ探しましょう。

途中で `m / 2 ∈ Ioc 0 1` が分かると、どの条件に使えるでしょうか。

```lean
example : ¬ ∃ m ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, m ≤ x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
最小元 m があれば 0 < m ≤ 1 である。m/2 も正で 1 以下なので同じ半開区間に属するが、m より小さい。最小性に反するので、この区間に最小元は存在しない。

### Lean での証明

```lean
example : ¬ ∃ m ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, m ≤ x := by
  intro he
  rcases he with ⟨m, hm, hmin⟩
  have hhalf : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := TextII.positiveHalfMem m hm
  have hle : m ≤ m / 2 := hmin (m / 2) hhalf
  linarith [hm.1]
```

</details>

## 第21問　閉区間の中で正の元を半分にする

整列順序では空でないどの部分集合にも最小元があります。この条件を否定するには、どの候補よりもさらに小さい元を取れる部分集合を一つ探しましょう。

途中で `0 ≤ ↑m ∧ ↑m ≤ 1` が分かると、どの条件に使えるでしょうか。

```lean
example (m : TextII.ClosedInterval) (hm : 0 < m.val) : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
閉区間でも正の点を半分にすれば、区間内のより小さい点が得られます。左端の 0 だけはこの方法で小さくできません。

### Lean での証明

```lean
example (m : TextII.ClosedInterval) (hm : 0 < m.val) : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hbound : (0 : ℝ) ≤ m.val ∧ m.val ≤ 1 := m.property
  constructor
  linarith [hm]
  linarith [hbound.2]
```

</details>

## 第22問　閉区間の通常の順序は整列順序でない

第18ワールドの `ClosedInterval` を再利用します。閉区間全体の最小元0の存在だけでは整列順序とはいえません。

```lean
example : ¬ TextII.HasLeastMembers (fun a b : TextII.ClosedInterval => a.val ≤ b.val) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
閉区間 [0,1] のうち正の元だけを取る。この部分集合は 1 を含むので空でない。どの元を半分にしても同じ部分集合にとどまり、値は小さくなる。よってこの部分集合に最小元はない。

### Lean での証明

```lean
example : ¬ TextII.HasLeastMembers (fun a b : TextII.ClosedInterval => a.val ≤ b.val) := by
  intro hw
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : {x : TextII.ClosedInterval | 0 < x.val}.Nonempty := ⟨⟨1, h1⟩, by norm_num⟩
  rcases hw _ hne with ⟨m, hm, hmin⟩
  change 0 < m.val at hm
  have hhalf : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := TextII.unitIntervalHalfMem m hm
  have hpos : (0 : ℝ) < m.val / 2 := by linarith
  have hle : m.val ≤ m.val / 2 := hmin ⟨m.val / 2, hhalf⟩ hpos
  linarith
```

</details>

## 第23問　三元集合の真部分集合に空集合が含まれる

包含で並べた集合族のうち、どの二つを取っても一方が他方を含むものを鎖と呼びます。鎖の中の極大元が鎖全体の上界になる理由を考えます。

途中で `0 ∈ univ` が分かると、どの条件に使えるでしょうか。

```lean
example : (∅ : Set (Fin 3)) ∈ TextII.properThree := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
空集合は三元集合の部分集合で、三元集合そのものとは違います。したがって真部分集合の全体には少なくとも一つ元があります。

### Lean での証明

```lean
example : (∅ : Set (Fin 3)) ∈ TextII.properThree := by
  intro h
  have hx : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := Set.mem_univ 0
  rw [← h] at hx
  exact hx
```

</details>

## 第24問　鎖の二つの元は比較可能

Mathlib の `IsChain` は異なる元の比較可能性を表します。反射的な関係 ≤ については `total` で同じ元の場合も含めた比較可能性が得られます。

```lean
example (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (X Y : Set (Fin 3)) (hX : X ∈ C) (hY : Y ∈ C) : X ⊆ Y ∨ Y ⊆ X := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
鎖の中では、どの二集合も一方が他方に含まれます。二集合が等しい場合も包含が成り立つので、比較から漏れません。

### Lean での証明

```lean
example (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (X Y : Set (Fin 3)) (hX : X ∈ C) (hY : Y ∈ C) : X ⊆ Y ∨ Y ⊆ X := by
  exact hC.total hX hY
```

</details>

## 第25問　鎖の極大元は鎖の上界になる

`Maximal` は集合への所属と極大性を表します。鎖では比較可能性があるため、鎖の極大元は最大元でもあります。

```lean
example (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (M : Set (Fin 3)) (hM : Maximal (fun X => X ∈ C) M) : ∀ X ∈ C, X ⊆ M := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
極大元と鎖の各元は比較できます。極大元を含む側の元でも極大性により一致するので、鎖のすべての元が極大元に含まれます。

### Lean での証明

```lean
example (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (M : Set (Fin 3)) (hM : Maximal (fun X => X ∈ C) M) : ∀ X ∈ C, X ⊆ M := by
  intro X hX
  rcases TextII.choiceChainComparable C hC X M hX hM.1 with hXM | hMX
  exact hXM
  exact hM.2 hX hMX
```

</details>

## 第26問　有限非空の鎖は極大元を持つ

ここでは鎖という仮定はまだ必要ありません。有限半順序集合の非空部分集合の極大元の存在定理を利用します。

```lean
example (C : Set (Set (Fin 3))) (hne : C.Nonempty) : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ C) M := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有限で空でない鎖では、より大きい元へ移る操作を際限なく続けることはできません。行き止まりの元が鎖の極大元です。

### Lean での証明

```lean
example (C : Set (Set (Fin 3))) (hne : C.Nonempty) : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ C) M := by
  have hfin : C.Finite := Set.toFinite C
  exact Set.Finite.exists_maximal hfin hne
```

</details>

## 第27問　全ての鎖が上界を持つ

包含で並べた集合族のうち、どの二つを取っても一方が他方を含むものを鎖と呼びます。鎖の中の極大元が鎖全体の上界になる理由を考えます。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example (C : Set (Set (Fin 3))) (hSub : C ⊆ TextII.properThree) (hChain : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) : ∃ M ∈ TextII.properThree, ∀ X ∈ C, X ⊆ M := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
鎖が空なら空集合が上界となる。空でなければ有限なので極大元 M がある。鎖の各元は M と比較でき、M より真に大きいことはないので M に含まれる。M 自身が求める真部分集合である。

### Lean での証明

```lean
example (C : Set (Set (Fin 3))) (hSub : C ⊆ TextII.properThree) (hChain : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) : ∃ M ∈ TextII.properThree, ∀ X ∈ C, X ⊆ M := by
  classical
  by_cases hne : C.Nonempty
  rcases TextII.finiteChainMaximal C hne with ⟨M, hM⟩
  refine ⟨M, hSub hM.1, ?_⟩
  exact TextII.chainMaximalUpper C hChain M hM
  refine ⟨∅, TextII.properThreeEmpty, ?_⟩
  intro X hX
  exact False.elim (hne ⟨X, hX⟩)
```

</details>

## 第28問　Zornの補題：三元集合の真部分集合の極大元

Zorn の補題が保証するのは極大元です。最大元とは異なります。この半順序集合は二元部分集合を三つ極大元として持ち、最大元はありません。

```lean
example : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ TextII.properThree) M := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
真部分集合からなる各鎖に上界を用意できたので、Zorn の補題を使えます。得られるのは真部分集合の中でこれ以上広げられない集合です。

### Lean での証明

```lean
example : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ TextII.properThree) M := by
  apply zorn_le₀ TextII.properThree
  exact TextII.properChainBound
```

</details>

## 第29問　整列順序の最小元による選択：証人の性質

整列順序があれば各非空集合から最小元を選ぶ規則が得られます。ただしこの Lean 定義は `Classical.choose` を使います。ZF 上の選択公理の導出を公理依存性まで再現するものではありません。

```lean
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) (i : ι) : TextII.leastChoice r hw A hA i ∈ A i ∧ ∀ x ∈ A i, r (TextII.leastChoice r hw A hA i) x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各集合の最小元を選べば、その元は集合に属し、ほかのどの元よりも小さいか等しくなります。前半が選択関数の条件、後半が選び方の特徴です。

### Lean での証明

```lean
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) (i : ι) : TextII.leastChoice r hw A hA i ∈ A i ∧ ∀ x ∈ A i, r (TextII.leastChoice r hw A hA i) x := by
  exact Classical.choose_spec (hw (A i) (hA i))
```

</details>

## 第30問　最小元を選ぶと選択関数になる

空でない集合ごとに最小元が存在するとします。その元が集合に入ること、他のどの元以下でもあること、ただ一つに決まることを分けて扱います。

ここで示すのは `TextII.IsChoiceFunction A (TextII.leastChoice r hw A hA)` です。

```lean
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.leastChoice r hw A hA) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各添字 i に対して A(i) の最小元を選ぶ。最小元の条件には A(i) に属することが含まれる。その部分だけを各 i で取り出せば、得られた関数は選択関数の条件を満たす。

### Lean での証明

```lean
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.leastChoice r hw A hA) := by
  intro i
  exact (TextII.leastChoiceSpec r hw A hA i).1
```

</details>

## 第31問　反対称性から最小元は一意

空でない集合ごとに最小元が存在するとします。その元が集合に入ること、他のどの元以下でもあること、ただ一つに決まることを分けて扱います。

途中で `r a b` が分かると、どの条件に使えるでしょうか。

```lean
example {α : Type*} (r : α → α → Prop) (hanti : TextII.RelAntisymm r) (S : Set α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hminA : ∀ x ∈ S, r a x) (hminB : ∀ x ∈ S, r b x) : a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
a も b も同じ集合の最小元だとする。b は集合の元なので a ≤ b であり、a も集合の元なので b ≤ a である。反対称性によって a と b は一致する。

### Lean での証明

```lean
example {α : Type*} (r : α → α → Prop) (hanti : TextII.RelAntisymm r) (S : Set α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hminA : ∀ x ∈ S, r a x) (hminB : ∀ x ∈ S, r b x) : a = b := by
  have hab : r a b := hminA b hb
  have hba : r b a := hminB a ha
  exact hanti a b hab hba
```

</details>

## 第32問　最小元の存在条件から選択関数の存在

空でない集合ごとに最小元が存在するとします。その元が集合に入ること、他のどの元以下でもあること、ただ一つに決まることを分けて扱います。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。

```lean
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各 A(i) は空でないので、仮定から最小元が存在する。各 i でその証人を返す関数を取る。最小元は A(i) に属するため、この関数は欲しかった選択関数である。

ZF では整列順序による一意な最小元のグラフを分出で作れます。ここでの Lean コードはその構成を表現しますが、`Classical.choose` に依存します。

### Lean での証明

```lean
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  refine ⟨TextII.leastChoice r hw A hA, ?_⟩
  exact TextII.leastChoiceValid r hw A hA
```

</details>

## 第33問　発展：零イデアルは真のイデアル

ここからは環論の先取りです。`CommRing` は単位元を持つ可換環、`Nontrivial` は0と1が異なる非自明性を保証します。`ProperIdeal` は四つの条件を直接表した学習用の定義です。

```lean
example {R : Type*} [CommRing R] [Nontrivial R] : TextII.ProperIdeal ({0} : Set R) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
零イデアルは加法と環の元による乗法で閉じています。自明でない環では 1 ≠ 0 なので 1 を含まず、真のイデアルです。

### Lean での証明

```lean
example {R : Type*} [CommRing R] [Nontrivial R] : TextII.ProperIdeal ({0} : Set R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exact Set.mem_singleton_iff.mpr rfl
  intro a b ha hb
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  have hb0 : b = 0 := Set.mem_singleton_iff.mp hb
  apply Set.mem_singleton_iff.mpr
  rw [ha0, hb0, add_zero]
  intro r a ha
  have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
  apply Set.mem_singleton_iff.mpr
  rw [ha0, mul_zero]
  intro h1
  exact one_ne_zero (Set.mem_singleton_iff.mp h1)
```

</details>

## 第34問　鎖の合併：0を含む

⋃₀ C は集合として与えられた族 C の合併です。`Set.mem_sUnion` は合併に属することを、族のある元に属することに帰着します。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hne : C.Nonempty) : (0 : R) ∈ ⋃₀ C := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
空でない鎖から一つイデアルを選べば、その中に 0 があります。したがって合併にも 0 が入ります。ここで鎖の非空性が役立ちます。

### Lean での証明

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hne : C.Nonempty) : (0 : R) ∈ ⋃₀ C := by
  rcases hne with ⟨J, hJ⟩
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).1⟩
```

</details>

## 第35問　鎖の合併：加法の閉性

加法の閉性を示すには、別々のイデアルに属する二つの元を同じイデアルに入れる必要があります。ここで鎖の仮定が重要です。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (a b : R) (ha : a ∈ ⋃₀ C) (hb : b ∈ ⋃₀ C) : a + b ∈ ⋃₀ C := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二元が別々のイデアルに入っていても、鎖なら大きいほうに二元がそろいます。そのイデアルで加法の閉性を使えば、和も合併に入ります。

### Lean での証明

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (a b : R) (ha : a ∈ ⋃₀ C) (hb : b ∈ ⋃₀ C) : a + b ∈ ⋃₀ C := by
  rcases Set.mem_sUnion.mp ha with ⟨I, hI, haI⟩
  rcases Set.mem_sUnion.mp hb with ⟨J, hJ, hbJ⟩
  rcases hC.total hI hJ with hIJ | hJI
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.1 a b (hIJ haI) hbJ⟩
  exact Set.mem_sUnion.mpr ⟨I, hI, (hP I hI).2.1 a b haI (hJI hbJ)⟩
```

</details>

## 第36問　鎖の合併：環の元による乗法の閉性

可換環の真のイデアルを、0 を含み、加法と環の元による乗法で閉じ、1 を含まない集合として扱います。二つの元を同じイデアルに入れるところで鎖の条件が効きます。

ここで示すのは `r * a ∈ ⋃₀ C` です。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (r a : R) (ha : a ∈ ⋃₀ C) : r * a ∈ ⋃₀ C := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
合併の元を含むイデアルを一つ選べば、環の任意の元を掛けた結果も同じイデアルに残ります。この性質には二つのイデアルの比較は不要です。

### Lean での証明

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (r a : R) (ha : a ∈ ⋃₀ C) : r * a ∈ ⋃₀ C := by
  rcases Set.mem_sUnion.mp ha with ⟨J, hJ, haJ⟩
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.2.1 r a haJ⟩
```

</details>

## 第37問　鎖の合併：1を含まない

可換環の真のイデアルを、0 を含み、加法と環の元による乗法で閉じ、1 を含まない集合として扱います。二つの元を同じイデアルに入れるところで鎖の条件が効きます。

1 を含むイデアル J が存在します。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) : (1 : R) ∉ ⋃₀ C := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
合併に 1 が属せば、鎖のどれか一つが 1 を含むことになります。どのイデアルも真であるため、これは起こりません。

### Lean での証明

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) : (1 : R) ∉ ⋃₀ C := by
  intro h1
  rcases Set.mem_sUnion.mp h1 with ⟨J, hJ, h1J⟩
  exact (hP J hJ).2.2.2 h1J
```

</details>

## 第38問　非空の鎖の合併は真のイデアル

可換環の真のイデアルを、0 を含み、加法と環の元による乗法で閉じ、1 を含まない集合として扱います。二つの元を同じイデアルに入れるところで鎖の条件が効きます。

ここで示すのは `TextII.ProperIdeal (⋃₀ C)` です。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (hne : C.Nonempty) : TextII.ProperIdeal (⋃₀ C) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
非空性から 0 の所属、鎖の比較可能性から加法の閉性、各イデアルの性質から乗法の閉性と 1 の非所属が従います。これで合併も真のイデアルです。

### Lean での証明

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (hne : C.Nonempty) : TextII.ProperIdeal (⋃₀ C) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exact TextII.idealUnionZero C hP hne
  intro a b ha hb
  exact TextII.idealUnionAdd C hP hC a b ha hb
  intro r a ha
  exact TextII.idealUnionMul C hP r a ha
  exact TextII.idealUnionNotOne C hP
```

</details>

## 第39問　合併は族の各元を含む

可換環の真のイデアルを、0 を含み、加法と環の元による乗法で閉じ、1 を含まない集合として扱います。二つの元を同じイデアルに入れるところで鎖の条件が効きます。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (J : Set R) (hJ : J ∈ C) : J ⊆ ⋃₀ C := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
族に属する一つの集合の元を取ると、その集合自身が合併への所属の証人です。したがって合併は包含順序で族の各元以上です。

### Lean での証明

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (J : Set R) (hJ : J ∈ C) : J ⊆ ⋃₀ C := by
  intro a ha
  exact Set.mem_sUnion.mpr ⟨J, hJ, ha⟩
```

</details>

## 第40問　反例：2の倍数と3の倍数の和集合はイデアルでない

二つのイデアルの和集合が常にイデアルになるわけではありません。2の倍数と3の倍数の和集合は加法の閉性を満たしません。

```lean
example : ¬ TextII.ProperIdeal (TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2 と 3 はどちらも和集合に入りますが、和の 5 は 2 の倍数でも 3 の倍数でもありません。比較できない二つのイデアルでは加法の閉性が崩れます。

### Lean での証明

```lean
example : ¬ TextII.ProperIdeal (TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3) := by
  intro h
  have h2 : (2 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inl ⟨1, by norm_num⟩
  have h3 : (3 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inr ⟨1, by norm_num⟩
  have h5 := h.2.1 2 3 h2 h3
  change (2 : ℤ) ∣ (2 + 3) ∨ (3 : ℤ) ∣ (2 + 3) at h5
  norm_num at h5
```

</details>

## 第41問　任意の真のイデアルの鎖は上界を持つ

可換環の真のイデアルを、0 を含み、加法と環の元による乗法で閉じ、1 を含まない集合として扱います。二つの元を同じイデアルに入れるところで鎖の条件が効きます。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {R : Type*} [CommRing R] [Nontrivial R] (C : Set (Set R)) (hSub : C ⊆ TextII.properIdeals) (hC : IsChain (fun I J : Set R => I ≤ J) C) : ∃ M ∈ TextII.properIdeals, ∀ J ∈ C, J ⊆ M := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
鎖が空でなければ合併を、空なら零イデアルを上界にできます。空の鎖では合併も空になり 0 を含まないため、別の上界が必要です。

### Lean での証明

```lean
example {R : Type*} [CommRing R] [Nontrivial R] (C : Set (Set R)) (hSub : C ⊆ TextII.properIdeals) (hC : IsChain (fun I J : Set R => I ≤ J) C) : ∃ M ∈ TextII.properIdeals, ∀ J ∈ C, J ⊆ M := by
  classical
  by_cases hne : C.Nonempty
  refine ⟨⋃₀ C, ?_, ?_⟩
  exact TextII.chainUnionProper C (fun J hJ => hSub hJ) hC hne
  intro J hJ
  exact TextII.idealUnionBound C J hJ
  refine ⟨({0} : Set R), TextII.zeroProperIdeal, ?_⟩
  intro J hJ
  exact False.elim (hne ⟨J, hJ⟩)
```

</details>

## 第42問　Zornの補題による極大イデアルの存在

真のイデアル全体の半順序集合に対し、空の鎖と非空の鎖の上界を準備しました。Zorn の補題がその極大元を保証します。

```lean
example {R : Type*} [CommRing R] [Nontrivial R] : ∃ M : Set R, Maximal TextII.ProperIdeal M := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
真のイデアルを包含で順序付ける。空の鎖には零イデアルを、空でない鎖にはその和集合を上界にできる。和を取る二元は鎖の比較可能性で同じイデアルに収まる。上界も真のイデアルだから Zorn の補題により極大元が存在する。

### Lean での証明

```lean
example {R : Type*} [CommRing R] [Nontrivial R] : ∃ M : Set R, Maximal TextII.ProperIdeal M := by
  apply zorn_le₀ (TextII.properIdeals : Set (Set R))
  exact TextII.idealChainBound
```

</details>
