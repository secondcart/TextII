# 第24回　選択公理

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全42問。空でない集合が無限に並ぶとき、すべての添字に一度に答える関数を作れるでしょうか。有限選択、規則で選べる場合、Zorn の補題を使う場合を比べます。

第12・22・32・42問の紙の課題は、ゲームの解説を開く前にも読めます。解答例はそれぞれ別に開いてください。[補助教材](../Test/World24Supplement.lean) には、整数の並べ替え、最小元の一意存在、第28・40問の別解と、`#print axioms` による確認を収めました。

通常の Lean で解答を試すときは、ファイルの冒頭に次の二行を置きます。

```lean
import Game.Topics.ChoiceAxiom
open Set
```

## 第1問　選択関数の条件

添字 `i` ごとに候補の集合 `A i` があります。関数 `c` がどの添字でも候補の中から一つ選んでいることを、どんな式で書けますか。

`A : ι → Set α` に対して、`c : ι → α` が `∀ i, c i ∈ A i` を満たすとき、`c` をこの族の選択関数と呼びます。

```lean
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ A i := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`TextII.IsChoiceFunction A c` は各添字での所属を一つにまとめた命題です。`hc i` とすると、指定した集合での条件だけを取り出せます。異なる添字で同じ値を選んでも構いません。

### Lean での証明

```lean
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ A i := by
  exact hc i
```

</details>

## 第2問　二つの集合で選び方を確かめる

第1問の添字を `Bool` にすると、所属を何回確認すればよいでしょうか。

`TextII.sampleChoiceFamily` は候補の集合を、`TextII.sampleChoiceValue` は選んだ数を返します。同じ添字で両方を計算してみましょう。

```lean
example : TextII.IsChoiceFunction TextII.sampleChoiceFamily TextII.sampleChoiceValue := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`false` のときは `1 ∈ {1, 4}`、`true` のときは `3 ∈ {2, 3, 5}` を確かめました。どちらにも複数の候補がありますが、関数が指定した値の所属だけを示せば十分です。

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

第2問の候補の集合のうち、一つだけを空にしたら、ほかの集合にいくら候補があっても選び方は作れるでしょうか。

```lean
example {ι α : Type*} (A : ι → Set α) (i : ι) (h : A i = ∅) : ¬ ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
選択関数があれば、空になった集合からも元が一つ得られるはずです。`c i ∈ ∅` という矛盾には、一か所での空性だけを使いました。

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

## 第4問　添字が一つもない族の選択関数

第3問では、選ぶべき集合が一つ空でした。添字の型そのものが `Empty` なら、選ぶべき場面は何回あるでしょうか。

`Empty.elim` は空の型から任意の型への関数です。

```lean
example {α : Type*} (A : Empty → Set α) : ∃ c : Empty → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
空の族では、一つも値を指定せずに空の関数が作れます。所属を確かめる添字もないので、選択条件が破れることはありません。これは `α` が空でも同じです。

### Lean での証明

```lean
example {α : Type*} (A : Empty → Set α) : ∃ c : Empty → α, TextII.IsChoiceFunction A c := by
  refine ⟨Empty.elim, ?_⟩
  intro i
  exact Empty.elim i
```

</details>

## 第5問　一般の選択で得た値の所属

第3問の障害が一つもなく、すべての `A i` が非空なら、どこから選んだ値の所属証明を得られるでしょうか。

`TextII.chooseFrom A h i` は `Classical.choose (h i)` と定義しました。`h i` は、条件を満たす元が存在するという証明です。

```lean
example {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.chooseFrom A h) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Classical.choose` が選ぶ元と、`Classical.choose_spec` が与えるその元の性質は対になっています。ここでの性質は、指定した `A i` への所属です。

### Lean での証明

```lean
example {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.chooseFrom A h) := by
  intro i
  exact Classical.choose_spec (h i)
```

</details>

## 第6問　すべての添字で同時に選ぶ

第5問で確かめた所属を使って、族全体の選択関数の存在をどう示せますか。

```lean
example {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各集合の非空性から `TextII.chooseFrom A h` という一つの関数を作り、第5問でその正しさを保証しました。任意の添字にわたる選び方を与えるため、関数の定義で `Classical.choose` を使っています。

### Lean での証明

```lean
example {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  refine ⟨TextII.chooseFrom A h, ?_⟩
  exact TextII.chooseFromValid A h
```

</details>

## 第7問　選んだ元を含む和集合

`c i` の所属先を `A i` から `⋃ j, A j` に広げるとき、選ばれた値がどの集合から来たかという情報をどう使いますか。

```lean
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ ⋃ j, A j := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Set.mem_iUnion` が要求するのは、その値を含む集合の添字です。もとの添字 `i` と所属 `hc i` がそのまま証人と証明になります。別の集合にも入っていて構いません。

### Lean での証明

```lean
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ ⋃ j, A j := by
  apply Set.mem_iUnion.mpr
  exact ⟨i, hc i⟩
```

</details>

## 第8問　選択関数の終域を和集合に絞る

第7問の所属証明を値に添えて終域を和集合に絞ると、選んだ値そのものは変わるでしょうか。

`TextII.intoChoiceUnion` の値は部分型の元です。画面の `↑` は、`.val` で元の型の値を読む操作を表します。

```lean
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : (TextII.intoChoiceUnion A c hc i).val ∈ A i := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対の第一成分はもとの `c i` で、第二成分は和集合への所属証明です。`.val` で値を取り出すと、示したい所属は `c i ∈ A i` になります。これが `hc i` の内容です。

### Lean での証明

```lean
example {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : (TextII.intoChoiceUnion A c hc i).val ∈ A i := by
  exact hc i
```

</details>

## 第9問　有限選択の出発点となる空の族

第6問で使った一般の選択に頼らずに、有限個の集合から選べるでしょうか。まず第4問の考え方を `Fin 0` に移します。

```lean
example {α : Type*} : ∀ A : Fin 0 → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin 0 → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Fin 0` の元には 0 未満の自然数が必要です。そのような元がないので、空の関数はすべての添字で選択条件を満たします。各集合の非空性を使う場面もありません。

### Lean での証明

```lean
example {α : Type*} : ∀ A : Fin 0 → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin 0 → α, TextII.IsChoiceFunction A c := by
  intro A hA
  refine ⟨Fin.elim0, ?_⟩
  intro i
  exact Fin.elim0 i
```

</details>

## 第10問　有限選択で先頭と残りをつなぐ

先頭で選ぶ値 `x` と、残りの選択関数 `c` が用意できたら、一本の関数にまとめても、各位置でその集合の元を選べているでしょうか。

`Fin.cases x c` は、`0` に `x`、`j.succ` に `c j` を返します。証明で使う `motive` には、添字 `k` ごとに示したい所属条件を書きます。

```lean
example {α : Type*} (n : ℕ) (A : Fin (n + 1) → Set α) (x : α) (c : Fin n → α) (hx : x ∈ A 0) (hc : TextII.IsChoiceFunction (fun i => A i.succ) c) : TextII.IsChoiceFunction A (Fin.cases x c) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Fin (n + 1)` の添字は先頭と後続に分かれます。先頭では `hx`、後続では `hc j` を使いました。`c j` の所属先が `A j.succ` になるのは、先頭の分だけ添字がずれるためです。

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

## 第11問　非空の集合が一つ増えたとき

第10問の二つの材料を、各集合の非空性と `n` 個の場合の帰納法の仮定からどう用意しますか。

```lean
example {α : Type*} (n : ℕ) (ih : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c) : ∀ A : Fin (n + 1) → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin (n + 1) → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
先頭の集合では存在の証明を一度分解します。残りは `fun i => A i.succ` という `n` 個の族です。帰納法の仮定が与えた関数と先頭の値をつなぎ、第10問で所属を確かめました。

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

## 第12問　有限選択を帰納法で証明する

第9問の出発点と第11問の帰納段階を結ぶには、集合の個数と集合族のどちらを先に量化しておけばよいでしょうか。

```lean
example {α : Type*} (n : ℕ) : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
集合が 0 個なら空の関数が使えます。`n` 個で選べると仮定し、`n + 1` 個の族を取ります。先頭の非空性から元を一つ取り、残りの `n` 個では帰納法の仮定を使います。二つをつなげばどの添字でも条件が成立します。こうして、どの有限個についても選択公理を使わずに選択関数の存在が示せました。

### Lean での証明

```lean
example {α : Type*} (n : ℕ) : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c := by
  revert n
  apply TextII.natInduction
  exact TextII.finiteChoiceZero
  exact TextII.finiteChoiceStep
```

</details>

### 紙で考える課題

自然数を添字とする非空集合の族を考えます。最初の `n` 個について選べることがすべての `n` で分かれば、それだけで全体の選択関数が得られますか。長さの異なる二つの選び方が、共通部分で食い違う例を考えてください。

<details>
<summary>紙の課題の解答例を開く</summary>

**それぞれの長さで選べることだけでは、まだ全体の関数は得られません。**

例えば、すべての $i$ で $A_i=\{0,1\}$ とします。長さ 1 では $(0)$、長さ 2 では $(1,0)$ と選んだとします。どちらも各位置で条件を満たしますが、最初の位置で値が違います。両方を最初の部分として持つ列はありません。この族自体には「いつも 0 を取る」という選択関数があります。例で確かめたのは、短い列を別々に作ると、つながらない場合があるということです。

| 求めるもの | 量化の順序 |
| --- | --- |
| 有限選択 | 各 $n$ に対して、$i<n$ の範囲で $c_n(i)\in A_i$ となる関数 $c_n$ が存在します。 |
| 可算選択 | 一つの関数 $c$ が存在し、すべての $i\in\mathbb N$ で $c(i)\in A_i$ となります。 |

長さ $n+1$ の選び方が、それまでの $n$ 個の値を必ず引き継ぐような列 $(c_n)$ が与えられれば、$c(i)=c_{i+1}(i)$ で十分です。逆に、全体の $c$ があれば、最初の $n$ 個に制限するだけでそのような列が得られます。ですから「各段階をそろえた列がある」と仮定すると、求めていたものをすでに仮定したことになります。

第12問の帰納法が保証するのは表の上段です。第15問では一般の選択公理を使って下段を得ます。第16問のようにすべての添字で使える式が分かるときは、その式で直接 $c$ を定義できます。

</details>

## 第13問　自然数の非空部分集合には最小元がある

候補がすべて自然数なら、どんな非空集合にも使える選び方があるでしょうか。

`TextII.HasLeastMembers r` は、空でないどの部分集合にも最小元があるという条件です。全順序がこれを満たすとき、整列順序と呼びます。自然数の通常の順序で確かめましょう。

```lean
example : TextII.HasLeastMembers (fun a b : ℕ => a ≤ b) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Nat.find hS` が返すのは、`S` に属する最小の自然数です。任意の集合について所属を計算できるとは限らないので、この証明では `Nat.find` に必要な判定を古典論理で与えました。自然数の最小元の存在は、集合論では選択公理なしで示せます。

### Lean での証明

```lean
example : TextII.HasLeastMembers (fun a b : ℕ => a ≤ b) := by
  classical
  intro S hS
  refine ⟨Nat.find hS, Nat.find_spec hS, ?_⟩
  intro x hx
  exact Nat.find_min' hS hx
```

ゲームではこの問題に `open scoped Classical` を設定してあります。通常の Lean では上の `classical` で、任意の集合への所属を判定するためのインスタンスをこの証明内だけで使えます。

</details>

## 第14問　閉区間の中点を選ぶ

両端 `a` と `b` が分かっている閉区間なら、中点を選ぶ規則は、区間が一点に縮んでも通用するでしょうか。

`Set.Icc a b` は両端を含む区間です。

```lean
example (a b : ℝ) (h : a ≤ b) : (a + b) / 2 ∈ Set.Icc a b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`a ≤ b` から `a ≤ (a + b) / 2 ≤ b` が得られます。端点を指定した区間の族なら、どの区間にもこの式が使えます。選ぶ値を定めるのに選択公理は要りません。

### Lean での証明

```lean
example (a b : ℝ) (h : a ≤ b) : (a + b) / 2 ∈ Set.Icc a b := by
  constructor
  linarith
  linarith
```

</details>

## 第15問　可算選択を一般の選択から得る

第12問の有限個から、`ℕ` を添字とする族に移ります。どの定理なら、すべての番号について同時に一つの関数を与えられますか。

```lean
example {α : Type*} (A : ℕ → Set α) (hA : ∀ n, (A n).Nonempty) : ∃ c : ℕ → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第6問の定理を、添字の型が `ℕ` の場合に適用しました。ここでは一般の選択を通じて `Classical.choose` を使いました。有限部分ごとに選べるという第12問の結論だけでは、それらが一つの関数の制限になるとは限りません。

### Lean での証明

```lean
example {α : Type*} (A : ℕ → Set α) (hA : ∀ n, (A n).Nonempty) : ∃ c : ℕ → α, TextII.IsChoiceFunction A c := by
  exact TextII.choiceExists A hA
```

</details>

## 第16問　隣り合う二数から一つ選ぶ

第15問と同じく集合が無限にあっても、`n` 番目の候補が `{n, n + 1}` と分かっていれば、添字をそのまま返せるでしょうか。

```lean
example : TextII.IsChoiceFunction TextII.adjacentFamily (fun n => n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の自然数 `n` について、`n` は `{n, n + 1}` の元です。したがって恒等写像が選択関数になります。すべての添字で使える式があるため、可算選択を仮定する必要はありません。

### Lean での証明

```lean
example : TextII.IsChoiceFunction TextII.adjacentFamily (fun n => n) := by
  intro n
  exact Set.mem_insert_iff.mpr (Or.inl rfl)
```

</details>

## 第17問　候補集合から添字を復元する

第16問の二つの候補集合には共通の元があるかもしれません。集合全体が等しければ、添字まで一致するでしょうか。

いま単射性を調べるのは、添字を候補集合に送る `TextII.adjacentFamily` です。

```lean
example : Function.Injective TextII.adjacentFamily := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`{n, n + 1} = {m, m + 1}` とします。`n` は右辺に属すので `m ≤ n`、`m` は左辺に属すので `n ≤ m` です。両方を合わせて `n = m` を得ます。共通の元があるという条件だけでは、この結論は出ません。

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

第13問の自然数を整数に替えると、通常の順序で最小元を選ぶ規則は、整数全体にも使えるでしょうか。

```lean
example : ¬ TextII.HasLeastMembers (fun a b : ℤ => a ≤ b) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
整数全体は 0 を含むので空ではありません。最小の整数を `m` とすると、整数 `m - 1` にも `m ≤ m - 1` が成り立つはずです。これは矛盾です。したがって通常の順序は整列順序ではありません。

### Lean での証明

```lean
example : ¬ TextII.HasLeastMembers (fun a b : ℤ => a ≤ b) := by
  intro hw
  rcases hw (Set.univ : Set ℤ) ⟨0, Set.mem_univ 0⟩ with ⟨m, hm, hmin⟩
  have hle : m ≤ m - 1 := hmin (m - 1) (Set.mem_univ (m - 1))
  omega
```

</details>

## 第19問　半開区間の正の元を半分にする

`(0, 1]` の中で点を左に動かしたいとき、どの点から出発しても半分にすれば区間に残るでしょうか。

`Set.Ioc 0 1` は左端を除き、右端を含む区間です。

```lean
example (m : ℝ) (hm : m ∈ Set.Ioc (0 : ℝ) 1) : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`0 < m ≤ 1` から `0 < m / 2 ≤ 1` が分かります。左端が開いているので、下側では正であるところまで示す必要があります。

### Lean での証明

```lean
example (m : ℝ) (hm : m ∈ Set.Ioc (0 : ℝ) 1) : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := by
  constructor
  linarith [hm.1]
  linarith [hm.2]
```

</details>

## 第20問　半開区間には最小元がない

第19問で同じ区間に戻ってきた点を、最小元の候補と比べるとどうなりますか。

```lean
example : ¬ ∃ m ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, m ≤ x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`m` が `(0, 1]` の最小元だとします。第19問より `m / 2` もこの区間に属するので、`m ≤ m / 2` です。一方、`m` は正ですから `m / 2 < m` です。よって最小元は存在しません。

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

## 第21問　閉区間の中で比較相手を作る

第19問で考えた実数を、今度は `[0, 1]` という型の元として扱います。半分にした値を同じ型に戻すには、何を示す必要がありますか。

`m.val` は画面では `↑m` と表示されます。`m.property` はその値が閉区間に属する証明です。

```lean
example (m : TextII.ClosedInterval) (hm : 0 < m.val) : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`m.val / 2` が両端の間にあることを確かめました。この所属の証明を値と組にすると `TextII.ClosedInterval` の元ができます。次の問題で正の元だけを考えるときは、`0 ≤ m.val / 2` に加えて `0 < m.val / 2` を確かめます。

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

閉区間 `[0, 1]` には最小元 0 があります。それでも整列順序と言えない理由を、どの部分集合で示せるでしょうか。

```lean
example : ¬ TextII.HasLeastMembers (fun a b : TextII.ClosedInterval => a.val ≤ b.val) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
正の元だけを取った部分集合は 1 を含みます。そこに最小元 `m` があるとすると、正の値 `m.val / 2` も第21問によって閉区間に入ります。これは元の候補より小さく、最小性に矛盾します。区間全体に最小元があるだけでは不十分です。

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

### 紙で考える課題

第18問で扱った整数を `0, −1, 1, −2, 2, …` の順に並べ直します。第19回の `TextII.intRank` を使ってこの順序を定義し、空でないどの部分集合にも最小元があることを示してください。整列可能定理と第18問はなぜ両立しますか。

<details>
<summary>紙の課題の解答例を開く</summary>

**第19回の番号に入れる前に、整数の符号を反転します。**

`TextII.intRank z` は正の整数を奇数番に、負の整数を正の偶数番に置きます。課題の順序を得るには、$\rho(z)$ を `TextII.intRank (-z)` とします。

| 整数 $z$ | 0 | −1 | 1 | −2 | 2 | −3 | 3 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `TextII.intRank z` | 0 | 2 | 1 | 4 | 3 | 6 | 5 |
| $\rho(z)$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |

$k\ge 1$ なら $\rho(-k)=2k-1$、$\rho(k)=2k$ です。これと $\rho(0)=0$ から、各自然数にちょうど一つの整数が対応します。

$a\preceq b$ を $\rho(a)\le \rho(b)$ で定めます。自然数の順序から反射性・推移性と任意の二元の比較が従い、$\rho$ の単射性から反対称性が従います。

空でない $S\subseteq\mathbb Z$ を取ると、番号の集合 $\rho[S]$ も空ではありません。第13問により最小の番号 $m$ があり、$m\in\rho[S]$ なので $\rho(a)=m$ となる $a\in S$ があります。どの $x\in S$ に対しても $\rho(a)\le\rho(x)$ です。したがって $a$ は新しい順序での $S$ の最小元です。

第18問は整数の**通常の順序**についての結果です。整列可能定理では順序を取り替えてよいので、両者は両立します。整数ではこの並べ方を具体的に指定できました。補助教材の `zigInjective` と `zigHasLeast` で、番号の単射性と最小元の存在を確認できます。

</details>

## 第23問　三元集合の真部分集合を一つ見つける

`Fin 3` の真部分集合を包含で並べます。空集合はこの族 `TextII.properThree` の元でしょうか。

ここでいう真部分集合は、`Fin 3` 全体とは異なる部分集合です。

```lean
example : (∅ : Set (Fin 3)) ∈ TextII.properThree := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
空集合には元がなく、`Fin 3` 全体には元があります。この違いから、真部分集合の族には少なくとも一つ元があると分かります。

### Lean での証明

```lean
example : (∅ : Set (Fin 3)) ∈ TextII.properThree := by
  intro h
  have hx : (0 : Fin 3) ∈ (Set.univ : Set (Fin 3)) := Set.mem_univ 0
  rw [← h] at hx
  exact hx
```

</details>

## 第24問　鎖の二つの元を比較する

包含で並ぶ族のどの二元も比較できるとき、その族を鎖と呼びます。同じ集合を二回選んだ場合にも比較できるでしょうか。

`IsChain` は異なる二元の比較を要求します。包含は反射的なので、`hC.total` を使えば一致する場合も扱えます。集合の順序 `X ≤ Y` は `X ⊆ Y` を表します。

```lean
example (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (X Y : Set (Fin 3)) (hX : X ∈ C) (hY : Y ∈ C) : X ⊆ Y ∨ Y ⊆ X := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二元が異なれば鎖の仮定が使え、等しければ自分自身を含むことが使えます。`hC.total hX hY` はこの両方を一つにまとめています。

### Lean での証明

```lean
example (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (X Y : Set (Fin 3)) (hX : X ∈ C) (hY : Y ∈ C) : X ⊆ Y ∨ Y ⊆ X := by
  exact hC.total hX hY
```

</details>

## 第25問　鎖の極大元は鎖の上界になる

極大元より真に大きい元がないことから、すべての元がその下にあると言えるのはなぜでしょうか。第24問の比較が鍵です。

`Maximal P M` の証明 `hM` から、`hM.1` で `P M` が、`hM.2` で `P X` かつ `M ≤ X` なら `X ≤ M` が得られます。

```lean
example (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (M : Set (Fin 3)) (hM : Maximal (fun X => X ∈ C) M) : ∀ X ∈ C, X ⊆ M := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
鎖の元 `X` と極大元 `M` を比べ、`M ⊆ X` なら極大性から `X ⊆ M` も得ます。鎖ではすべての元を比較できるため、極大元が最大元になります。

### Lean での証明

```lean
example (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (M : Set (Fin 3)) (hM : Maximal (fun X => X ∈ C) M) : ∀ X ∈ C, X ⊆ M := by
  intro X hX
  rcases TextII.choiceChainComparable C hC X M hX hM.1 with hXM | hMX
  exact hXM
  exact hM.2 hX hMX
```

</details>

## 第26問　有限で空でない族に極大元を見つける

第25問では極大元を仮定しました。`Fin 3` の部分集合の族なら、極大元の存在そのものに鎖の仮定が要るでしょうか。

```lean
example (C : Set (Set (Fin 3))) (hne : C.Nonempty) : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ C) M := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Fin 3` の部分集合は 8 個しかないので、どの族も有限です。空でなければ、元の個数が最も多い集合は真に拡大できません。この議論に鎖の仮定は要りません。

### Lean での証明

```lean
example (C : Set (Set (Fin 3))) (hne : C.Nonempty) : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ C) M := by
  have hfin : C.Finite := Set.toFinite C
  exact Set.Finite.exists_maximal hfin hne
```

</details>

## 第27問　空の鎖も含めて真部分集合の上界を探す

鎖の上界を `Fin 3` 全体にしてしまうと、真部分集合という条件が破れます。鎖が空の場合にも、条件を満たす上界が見つかりますか。

```lean
example (C : Set (Set (Fin 3))) (hSub : C ⊆ TextII.properThree) (hChain : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) : ∃ M ∈ TextII.properThree, ∀ X ∈ C, X ⊆ M := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`by_cases` で排中律を使い、鎖に元があるかどうかで分けます。非空なら第26問で極大元を取り、第25問でそれが上界だと分かります。これは鎖に属するので真部分集合です。鎖が空なら、包含を確かめる相手がありません。第23問で真部分集合と示した空集合を上界にできます。

### Lean での証明

```lean
example (C : Set (Set (Fin 3))) (hSub : C ⊆ TextII.properThree) (hChain : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) : ∃ M ∈ TextII.properThree, ∀ X ∈ C, X ⊆ M := by
  by_cases hne : C.Nonempty
  rcases TextII.finiteChainMaximal C hne with ⟨M, hM⟩
  refine ⟨M, hSub hM.1, ?_⟩
  exact TextII.chainMaximalUpper C hChain M hM
  refine ⟨∅, TextII.properThreeEmpty, ?_⟩
  intro X hX
  exact False.elim (hne ⟨X, hX⟩)
```

</details>

## 第28問　Zorn の補題で真部分集合の極大元を得る

第27問でどの鎖にも上界を与えました。Zorn の補題を使うと、鎖を一つに固定せず、真部分集合の族全体で何が言えるでしょうか。

`zorn_le₀` は、空の鎖を含めて調べ、上界をもとの族の中に取る形の定理です。

```lean
example : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ TextII.properThree) M := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
三元集合の真部分集合のうち、二元集合はどれも極大です。互いに比較できないので、最大元はありません。ここでは Zorn の補題を練習しましたが、この有限例の存在は第26問と第23問だけでも示せます。

### Lean での証明

```lean
example : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ TextII.properThree) M := by
  apply zorn_le₀ TextII.properThree
  exact TextII.properChainBound
```

</details>

## 第29問　最小元を選んだときに得られる二つの性質

第13問の自然数で使った最小元の考え方を、任意の関係 `r` に移します。`A i` の最小元を取ったとき、同時にどんな二つの情報が得られますか。

`hw (A i) (hA i)` は最小元の存在を保証します。`TextII.leastChoice` は、この存在証明に `Classical.choose` を使って値を定めた関数です。

```lean
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) (i : ι) : TextII.leastChoice r hw A hA i ∈ A i ∧ ∀ x ∈ A i, r (TextII.leastChoice r hw A hA i) x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Classical.choose_spec` から、選んだ値が `A i` に入ることと、どの `x ∈ A i` に対しても選んだ値 `m` が `r m x` を満たすことを得ました。`hw` だけでは最小元の一意性までは言えません。

### Lean での証明

```lean
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) (i : ι) : TextII.leastChoice r hw A hA i ∈ A i ∧ ∀ x ∈ A i, r (TextII.leastChoice r hw A hA i) x := by
  exact Classical.choose_spec (hw (A i) (hA i))
```

</details>

## 第30問　最小元の所属から選択条件を得る

第29問で得た所属と最小性のうち、第1問の選択関数の条件に必要なのはどちらでしょうか。

```lean
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.leastChoice r hw A hA) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の添字 `i` を取ります。第29問の連言の第一成分から、選んだ最小元が `A i` に入ると分かります。これがすべての添字で成り立つので、選択関数です。

### Lean での証明

```lean
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.leastChoice r hw A hA) := by
  intro i
  exact (TextII.leastChoiceSpec r hw A hA i).1
```

</details>

## 第31問　反対称性から最小元の一意性を示す

同じ集合で `a` と `b` がどちらも最小だとします。第29問で仮定しなかった反対称性を加えると、二つの値の一致をどう導けますか。

```lean
example {α : Type*} (r : α → α → Prop) (hanti : TextII.RelAntisymm r) (S : Set α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hminA : ∀ x ∈ S, r a x) (hminB : ∀ x ∈ S, r b x) : a = b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`b ∈ S` なので `a` の最小性から `r a b` を得ます。同様に `a ∈ S` なので `b` の最小性から `r b a` を得ます。二方向の比較に反対称性を使うと `a = b` です。

### Lean での証明

```lean
example {α : Type*} (r : α → α → Prop) (hanti : TextII.RelAntisymm r) (S : Set α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hminA : ∀ x ∈ S, r a x) (hminB : ∀ x ∈ S, r b x) : a = b := by
  have hab : r a b := hminA b hb
  have hba : r b a := hminB a ha
  exact hanti a b hab hba
```

</details>

## 第32問　最小元の存在から選択関数を作る

第30問の選択条件だけで、選択関数の存在を示せますか。第31問の反対称性が今回の仮定に含まれているかにも注目しましょう。

```lean
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各 `A i` に最小元が存在するので、第29問の定義でその一つを取ります。第30問によって得られた関数は各集合から値を選んでいます。今回は反対称性を仮定していないので、値が一意に定まるとは限りません。この Lean の証明には `Classical.choose` が入っています。

### Lean での証明

```lean
example {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  refine ⟨TextII.leastChoice r hw A hA, ?_⟩
  exact TextII.leastChoiceValid r hw A hA
```

</details>

### 紙で考える課題

`r` が整列順序なら、第31問を使って各添字で選ぶ値が一意だと示せます。そのとき ZF では、どんな条件で関数のグラフを作れますか。この問の仮定と、`TextII.leastChoice` の定義で使った選択を区別して説明しましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

**一意に決まる値をすべて集めると、それが関数のグラフになります。**

添字集合を $I$、候補の集合族を $(A_i)_{i\in I}$ とします。すべての $A_i$ が空でなく、同じ整列順序 $r$ が与えられているとします。$U=\bigcup_{i\in I}A_i$ と置き、積集合 $I\times U$ から次の条件で分出します。

$$
G=\{(i,m)\in I\times U\mid m\in A_i\ \land\ (\forall x\in A_i,\ r(m,x))\}.
$$

- **存在**　$A_i$ が空でないので最小元があり、$G$ の第 $i$ 行には少なくとも一つの組があります。
- **一意性**　同じ行に $(i,m)$ と $(i,n)$ があれば、最小性から $r(m,n)$ と $r(n,m)$ が得られます。第31問の反対称性により $m=n$ です。

これで $G$ は定義域が $I$ の関数になり、各値は $A_i$ に属します。ZF でこのグラフを作る際に、さらに選択公理を加える必要はありません。任意の集合に整列順序を与えられると主張する段階は、ここでは仮定した部分です。

**第32問の仮定を確認しましょう。** `TextII.HasLeastMembers r` が与えるのは最小元の存在です。例えば二元集合で、どんな二元についても `r x y` が真なら、二つとも最小元の条件を満たします。第32問には反対称性の仮定がないため、第29問の `TextII.leastChoice` は `Classical.choose` で一つを取り出します。補助教材の `uniqueLeastGraph` では反対称性を加え、各行の一意存在を選択公理なしで証明しています。

</details>

## 第33問　零イデアルは真のイデアル

第28問では、極大元を探す族に空集合が入っていました。可換環の真のイデアルを包含で並べるとき、いちばん小さい候補は何でしょうか。

`[CommRing R]` は単位元のある可換環、`[Nontrivial R]` は `0 ≠ 1` を保証します。ここでは 0 を含み、加法と環の任意の元による乗法で閉じ、1 を含まない集合を真のイデアルと呼びます。乗法に `-1` を使えば加法逆元も得られます。

```lean
example {R : Type*} [CommRing R] [Nontrivial R] : TextII.ProperIdeal ({0} : Set R) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`{0}` は加法で閉じ、環のどの元を掛けても 0 に戻ります。最後に `1 ∉ {0}` を示すところで環の非自明性を使いました。`{0}` はすべての真のイデアルに含まれます。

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

## 第34問　非空の族の合併に零が入る

第33問の四つの条件を、イデアルの族 `C` の合併で確かめます。どのイデアルにも 0 が入るのに、なぜ族の非空性が必要なのでしょうか。

`⋃₀ C` は、`C` に属する集合の元をすべて集めた集合です。`Set.mem_sUnion` を使うと、どの集合から来たかを指定できます。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hne : C.Nonempty) : (0 : R) ∈ ⋃₀ C := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
族が空でなければ、その中のイデアルを一つ取れます。そこに 0 が属すので、合併にも属します。空の族の合併は空集合なので、この条件を満たしません。

### Lean での証明

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hne : C.Nonempty) : (0 : R) ∈ ⋃₀ C := by
  rcases hne with ⟨J, hJ⟩
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).1⟩
```

</details>

## 第35問　鎖の合併が加法で閉じる理由

`a` と `b` が別々のイデアルから来たとき、二つを足してよいのはどこでしょうか。第24問と同じく、鎖の二元を比較してみましょう。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (a b : R) (ha : a ∈ ⋃₀ C) (hb : b ∈ ⋃₀ C) : a + b ∈ ⋃₀ C := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
所属先を `I` と `J` とします。`I ⊆ J` なら `J` の中で、`J ⊆ I` なら `I` の中で足せます。第24問と同じく `hC.total` が等しい場合も含めて比較を与えるので、どの場合でも和が合併に入ります。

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

## 第36問　合併が環の元による乗法で閉じる理由

第35問では二つの所属先を比べました。積 `r * a` で `r` が環の任意の元なら、イデアルはいくつ必要でしょうか。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (r a : R) (ha : a ∈ ⋃₀ C) : r * a ∈ ⋃₀ C := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`a` が属するイデアルを一つ取れば、`r` がそのイデアルに入るかどうかにかかわらず `r * a` も入ります。したがってこの段階では鎖の仮定を使いません。

### Lean での証明

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (r a : R) (ha : a ∈ ⋃₀ C) : r * a ∈ ⋃₀ C := by
  rcases Set.mem_sUnion.mp ha with ⟨J, hJ, haJ⟩
  exact Set.mem_sUnion.mpr ⟨J, hJ, (hP J hJ).2.2.1 r a haJ⟩
```

</details>

## 第37問　合併に単位元が入らない理由

一つ一つのイデアルは真でも、全部を合わせたところで初めて 1 が入ることはあるでしょうか。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) : (1 : R) ∉ ⋃₀ C := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
合併に 1 があれば、もとの族のどこか一つにも 1 が入ります。これはそのイデアルが真であることに反します。合併に元が入るための存在条件だけで十分です。

### Lean での証明

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) : (1 : R) ∉ ⋃₀ C := by
  intro h1
  rcases Set.mem_sUnion.mp h1 with ⟨J, hJ, h1J⟩
  exact (hP J hJ).2.2.2 h1J
```

</details>

## 第38問　非空の鎖の合併は真のイデアル

第34〜37問を合わせます。非空性を使う条件と、鎖であることを使う条件を区別できますか。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (hP : ∀ I ∈ C, TextII.ProperIdeal I) (hC : IsChain (fun I J : Set R => I ≤ J) C) (hne : C.Nonempty) : TextII.ProperIdeal (⋃₀ C) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
零の所属には非空性を、和の所属には鎖の比較可能性を使いました。環の元による乗法の閉性と単位元の非所属には、各イデアルの条件だけで十分でした。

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

## 第39問　合併はもとの各集合の上界になる

第38問で合併が真のイデアルだと分かりました。それが包含順序で族の上界だと示すには、どの所属条件を使えばよいでしょうか。

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (J : Set R) (hJ : J ∈ C) : J ⊆ ⋃₀ C := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`J ∈ C` なら `J` のどの元も `⋃₀ C` に入ります。この包含にはイデアルの性質も鎖の仮定も使いません。合併が要求された族に属するかどうかは、第38問で別に確認しています。

### Lean での証明

```lean
example {R : Type*} [CommRing R] (C : Set (Set R)) (J : Set R) (hJ : J ∈ C) : J ⊆ ⋃₀ C := by
  intro a ha
  exact Set.mem_sUnion.mpr ⟨J, hJ, ha⟩
```

</details>

## 第40問　鎖の条件を外すと和集合はどうなるか

第35問で使った比較ができないと、何が起きるでしょうか。二つの倍数の集合を見て、和集合のどの二元を足すと外に出るか探してみましょう。

```lean
example : ¬ TextII.ProperIdeal (TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
例えば 2 は一方の集合に、3 はもう一方に入ります。和の 5 は 2 の倍数でも 3 の倍数でもありません。この二つのイデアルは互いに相手を含まず、和集合は加法で閉じていません。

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

## 第41問　真のイデアルの鎖に上界を与える

第27問と同じく、鎖が空の場合も扱います。第38問の合併が使えない場合には、第33問のどの集合が役立つでしょうか。

`hSub : C ⊆ TextII.properIdeals` が、各集合は真のイデアルだという証明を与えます。第24問と同じく `hC.total` で比較する部分は、第35問を経て第38問の中に入っています。

```lean
example {R : Type*} [CommRing R] [Nontrivial R] (C : Set (Set R)) (hSub : C ⊆ TextII.properIdeals) (hC : IsChain (fun I J : Set R => I ≤ J) C) : ∃ M ∈ TextII.properIdeals, ∀ J ∈ C, J ⊆ M := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`by_cases` で排中律を使いました。非空なら、第38問で合併が真のイデアルとなり、第39問で上界になります。空なら合併に 0 が入らないので、第33問の零イデアルを使います。空の鎖には、包含を確かめる相手がありません。

### Lean での証明

```lean
example {R : Type*} [CommRing R] [Nontrivial R] (C : Set (Set R)) (hSub : C ⊆ TextII.properIdeals) (hC : IsChain (fun I J : Set R => I ≤ J) C) : ∃ M ∈ TextII.properIdeals, ∀ J ∈ C, J ⊆ M := by
  by_cases hne : C.Nonempty
  refine ⟨⋃₀ C, ?_, ?_⟩
  exact TextII.chainUnionProper C hSub hC hne
  intro J hJ
  exact TextII.idealUnionBound C J hJ
  refine ⟨({0} : Set R), TextII.zeroProperIdeal, ?_⟩
  intro J hJ
  exact False.elim (hne ⟨J, hJ⟩)
```

</details>

## 第42問　Zorn の補題で極大イデアルを得る

第28問の三元集合と違い、真のイデアル全体が有限とは限りません。それでも第41問で用意できたものは何でしょうか。

目標の `Maximal TextII.ProperIdeal M` は、`M` が真のイデアルであり、真のイデアルのまま厳密に大きくできないことを表します。

```lean
example {R : Type*} [CommRing R] [Nontrivial R] : ∃ M : Set R, Maximal TextII.ProperIdeal M := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
単位元を持つ非自明な可換環で、真のイデアル全体を包含で順序付けます。非空の鎖には合併を、空の鎖には零イデアルを上界として取れます。したがって Zorn の補題により極大元が存在します。これが極大イデアルです。第28問の有限例は直接調べられましたが、すべての非自明な可換環についてのこの主張は、ZF 上で選択公理と同値です。

### Lean での証明

```lean
example {R : Type*} [CommRing R] [Nontrivial R] : ∃ M : Set R, Maximal TextII.ProperIdeal M := by
  apply zorn_le₀ (TextII.properIdeals : Set (Set R))
  exact TextII.idealChainBound
```

### 第24回のまとめ

#### 選択関数と空集合

選択関数は、すべての添字で `c i ∈ A i` を満たす関数です。候補が一か所でも空なら選べません。添字が空なら、条件を破る添字もなく、空の関数が使えます。

#### 有限個から無限個へ

有限選択は一つずつ選んでつなぐ帰納法で証明できました。可算選択は、自然数のすべての添字で働く一つの関数を保証します。第15問では添字の型を限定しない一般の選択から導きました。中点や隣り合う二数の小さい方のように、選び方を式で書ける族もあります。

#### 整列順序と最小元

整列順序では、どの非空部分集合にも最小元があります。反対称性からそれは一意です。すでに整列順序があれば、最小元を取る規則が使えます。整数や閉区間の通常の順序では、この規則が使えない部分集合を見つけました。

#### 極大元と最大元

極大元の上には、それより真に大きい元がありません。最大元はすべての元以上です。鎖では二元を比較できるため、極大元があれば最大元です。族全体が鎖でなくても、どの鎖にも族の中で上界があれば、Zorn の補題で極大元が得られます。

#### 真のイデアルの鎖

非空の鎖の合併には 0 が入り、二元を一つのイデアルに集めて足せます。環の元を掛けても閉じていて、1 は入りません。空の鎖には零イデアルを使いました。第28問の有限例は直接扱えますが、第42問では任意の非自明な可換環について極大イデアルを得るために Zorn の補題を使いました。

#### 排中律と選択公理

第5・6・15・29問では、定義や定理を通じて `Classical.choose` を使いました。第13問は `Nat.find` に必要な所属の判定に古典論理を使い、第27・41問は `by_cases` で鎖の非空性について排中律を使いました。第28・42問で使った Zorn の補題は、ZF 上で選択公理と同値です。第28問は有限性だけでも解けます。第42問のように、すべての非自明な可換環に極大イデアルが存在すると保証する主張は、ZF 上で選択公理と同値になります。Lean のライブラリが使う公理と、一つの具体例で選び方を定めるのに必要な仮定は区別しましょう。

[第19回「可算集合」](world19.md) の第54・56問で、分母ごとに選ぶ方法と共通の式を使う方法を比べ直せます。[第23回「ZFCの公理を眺める」](world23.md) の第33〜35問では、選ぶ対象の型が添字で変わる場合も扱います。

</details>

### 紙で考える課題

第28問の極大元を、第26問を使って Zorn の補題なしで求めてください。第42問でも同じ議論ができるのは、例えばどんな環でしょうか。任意の非自明な可換環での主張と、一つの環で例を挙げることを区別し、選択公理の役割を比べましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

**三元集合の真部分集合には、極大元が三つあります。**

第23問で空集合がこの族の元だと示しました。これで族は非空です。第26問にこの族と非空性を渡せば、Zorn の補題を使わずに極大元の存在が従います。補助教材の `properThreeDirect` がこの別解です。

![三元集合の真部分集合を包含で並べた図。下から空集合、三つの一点集合、三つの二元集合。上段の三つがすべて極大です。](world24-maximal.svg)

図の線を上にたどると、元を一つ追加できます。空集合と一点集合には上に進む線があります。二元集合にさらに元を足すと全体になり、真部分集合の族を出ます。したがって極大元は `{0, 1}`、`{0, 2}`、`{1, 2}` です。三つをすべて含む真部分集合はないので、最大元はありません。

**有限環にも使える議論です。** 単位元を持つ非自明な有限可換環では、零イデアルが真のイデアルなので、その族は非空です。環の部分集合は有限個しかないので、真のイデアルのうち要素数が最大のものを一つ取れます。これを真に含む真のイデアルがあれば要素数が増えてしまうので、取ったものは極大です。ここで使ったのは第26問と同じ有限性の議論です。

**任意の環を一度に扱うには何が必要でしょうか。** 第42問では真のイデアルの族が有限とは限りません。第41問が与える鎖の上界を使い、Zorn の補題で極大元を得ます。個別の環なら、例えば整数環で $2\mathbb Z$ は商が二元体なので極大です。一方、単位元を持つ非自明な可換環すべてについて極大イデアルが存在するという Krull の定理は、ZF 上で選択公理と同値です。逆向きの含意については [Wilfrid Hodges, *Krull Implies Zorn*（1979）](https://people.math.ethz.ch/~halorenz/4students/Algebra/Hodges_Krull_Zorn.pdf) を参照してください。

**Lean での依存関係**　`#print axioms` は使ったライブラリの内側もたどります。第26問に依存する `properThreeDirect` の出力にも `Classical.choice` が現れますが、上の七つの集合を調べる議論には選択公理は要りません。

</details>
