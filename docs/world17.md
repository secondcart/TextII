# 第17回　有限集合と無限集合

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全45問。元の数の一意性を帰納法で証明し、無限集合と比較することが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World17Supplement.lean)

## 第1問　Fin n の元に含まれる範囲の証明

番号は1から n、Leanの `Fin n` は0から n-1です。`i.val` は自然数、`i.isLt` は `i.val < n` の証明です。

```lean
example (n : ℕ) (i : Fin n) : i.val < n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Fin n` の元 i は自然数の値とその値が n 未満である証明を持ちます。範囲の条件は型の中にすでに用意されています。

### Lean での証明

```lean
example (n : ℕ) (i : Fin n) : i.val < n := by
  exact i.isLt
```

</details>

## 第2問　Fin 0 に元は存在しない

`Nonempty` は対象が少なくとも一つ存在するという命題です。`Fin 0` の元が存在すると矛盾します。

```lean
example : ¬ Nonempty (Fin 0) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Fin 0` に元があれば、その値は 0 未満の自然数になります。そのような自然数はないので、`Fin 0` には元がありません。

### Lean での証明

```lean
example : ¬ Nonempty (Fin 0) := by
  intro h
  rcases h with ⟨i⟩
  have hi : i.val < 0 := i.isLt
  omega
```

</details>

## 第3問　Fin n は有限型

`Finite α` は有限性を表す命題で、`Fintype α` は全要素の列挙データを持つ型クラスです。`infer_instance` は既存の型クラスの証明を探索します。

```lean
example (n : ℕ) : Finite (Fin n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
0 から n 未満までの自然数は有限個しかありません。したがって `Fin n` は、有限集合を番号で表すときの基準になります。

### Lean での証明

```lean
example (n : ℕ) : Finite (Fin n) := by
  infer_instance
```

</details>

## 第4問　Fin n の要素数

`Fintype.card` は列挙データをもとに要素数を表します。第13回で学んだ `Fintype.card_fin` を使います。

```lean
example (n : ℕ) : Fintype.card (Fin n) = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Fin n` の要素数は n です。n = 0 も同じ式に含まれるので、空集合から始める帰納法に使えます。

### Lean での証明

```lean
example (n : ℕ) : Fintype.card (Fin n) = n := by
  simp only [Fintype.card_fin]
```

</details>

## 第5問　有限性から番号付けを得る

有限であることと列挙データは違います。`letI` で局所的な型クラスの情報を追加できます。`Nonempty (α ≃ β)` は全単射が存在するという命題で、α ≃ β は全単射と逆写像を持つ構造の型です。

```lean
example {α : Type*} [Finite α] : ∃ n : ℕ, Nonempty (α ≃ Fin n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有限型には重複や欠番のない番号付けが存在します。どの番号付けを採用するかを決める前でも、ある `Fin n` と全単射があることは言えます。

### Lean での証明

```lean
example {α : Type*} [Finite α] : ∃ n : ℕ, Nonempty (α ≃ Fin n) := by
  letI : Fintype α := Fintype.ofFinite α
  refine ⟨Fintype.card α, ?_⟩
  exact ⟨Fintype.equivFin α⟩
```

</details>

## 第6問　対応する元を除く：順方向の値

全単射 e の定義域から p を除き、終域から e p を除きます。`e.injective` は単射性です。

```lean
example {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : e x.val ≠ e p := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
元を一つ除いた後も、残った入力での値は元の全単射と同じです。単射性により、除いた元の行き先にほかの入力が写ることはありません。

### Lean での証明

```lean
example {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : e x.val ≠ e p := by
  intro h
  exact x.property (e.injective h)
```

</details>

## 第7問　対応する元を除く：逆方向の値

逆写像 `e.symm` も、除いた元に到達しないことを示します。`e.apply_symm_apply y` は `e (e.symm y) = y` です。

```lean
example {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : e.symm y.val ≠ p := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
除いた値とは異なる出力を逆にたどると、除いた入力には戻りません。したがって逆写像も残った集合に制限できます。

### Lean での証明

```lean
example {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : e.symm y.val ≠ p := by
  intro h
  have heq : e (e.symm y.val) = e p := congrArg (fun x : α => e x) h
  rw [e.apply_symm_apply] at heq
  exact y.property heq
```

</details>

## 第8問　対応する元を除く：全単射の構成

`removePair` は順方向と逆方向の写像を部分型に制限し、両側の逆写像条件を `Subtype.ext` と元の全単射から証明した構造です。定義は補助教材にも収録します。

```lean
example {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p x).val = e x.val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対応する一組を取り除くと、残りの元について元の写像と逆写像が使えます。この二つを組み合わせれば残り同士の全単射になります。

### Lean での証明

```lean
example {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p x).val = e x.val := by
  rfl
```

</details>

## 第9問　対応する元を除く：左逆写像

全単射で対応する一組を両側から取り除きます。残った部分への写像とその逆写像を作れば、ひと回り小さな全単射が得られます。

部分型の等号は元の値の等号に帰着できます。

```lean
example {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p).symm (TextII.removePair e p x) = x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
制限した写像を順方向、逆方向とたどると元の入力に戻ります。部分型の等号には値の一致だけで十分です。

### Lean での証明

```lean
example {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p).symm (TextII.removePair e p x) = x := by
  apply Subtype.ext
  exact e.symm_apply_apply x.val
```

</details>

## 第10問　対応する元を除く：右逆写像

全単射で対応する一組を両側から取り除きます。残った部分への写像とその逆写像を作れば、ひと回り小さな全単射が得られます。

逆方向についても同じ考え方を確認します。

```lean
example {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : TextII.removePair e p ((TextII.removePair e p).symm y) = y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
出力の側から出発しても、逆写像の後に元の写像を使えば同じ出力に戻ります。除いた一組以外の対応に欠けはありません。

### Lean での証明

```lean
example {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : TextII.removePair e p ((TextII.removePair e p).symm y) = y := by
  apply Subtype.ext
  exact e.apply_symm_apply y.val
```

</details>

## 第11問　番号を一つ除いて詰め直す

`finSuccAboveEquiv p` は `Fin n` から `Fin (n+1)` の p を除いた部分型への全単射です。番号を詰める写像はその逆向きです。

```lean
example (n : ℕ) (p : Fin (n + 1)) : Nonempty (Fin n ≃ {x : Fin (n + 1) // x ≠ p}) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
n + 1 個の番号からどの一つを除いても、残りには 0 から n 未満の番号を振り直せます。除く番号が端にある必要はありません。

### Lean での証明

```lean
example (n : ℕ) (p : Fin (n + 1)) : Nonempty (Fin n ≃ {x : Fin (n + 1) // x ≠ p}) := by
  exact ⟨finSuccAboveEquiv p⟩
```

</details>

## 第12問　帰納法の準備：一つ小さい全単射

三つの全単射を合成します。`e.trans d` は e を適用してから d を適用する合成です。`Fin.last m` と `e (Fin.last m)` を取り除きます。

```lean
example (m n : ℕ) (e : Fin (m + 1) ≃ Fin (n + 1)) : Nonempty (Fin m ≃ Fin n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
対応する一組を除いて両側の番号を詰め直すと、元の全単射から両方の個数を一つ減らした全単射が得られます。ここで帰納仮定が使えます。

### Lean での証明

```lean
example (m n : ℕ) (e : Fin (m + 1) ≃ Fin (n + 1)) : Nonempty (Fin m ≃ Fin n) := by
  exact ⟨TextII.smallerFinEquiv m n e⟩
```

</details>

## 第13問　帰納法の基底段階

`Fin 0` と `Fin n` の全単射があれば n = 0 です。n=0 と後続の場合に分けます。

```lean
example : ∀ n : ℕ, (Fin 0 ≃ Fin n) → 0 = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
全単射があり n が正なら、右側の番号 0 を逆写像で戻すと、空の型 `Fin 0` に元ができてしまう。したがって n は 0 である。

### Lean での証明

```lean
example : ∀ n : ℕ, (Fin 0 ≃ Fin n) → 0 = n := by
  intro n e
  cases n
  rfl
  exact Fin.elim0 (e.symm 0)
```

</details>

## 第14問　両方が後続の場合

帰納法の仮定 `ih` は任意の n に対する命題です。小さい全単射を作り、`ih` を適用します。

```lean
example (m n : ℕ) (ih : ∀ k : ℕ, (Fin m ≃ Fin k) → m = k) (e : Fin (m + 1) ≃ Fin (n + 1)) : m + 1 = n + 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
対応する一組を取り去ると `Fin m` と `Fin n` の間の全単射が残る。帰納法の仮定より m = n である。両辺に 1 を足して求める等式を得る。

### Lean での証明

```lean
example (m n : ℕ) (ih : ∀ k : ℕ, (Fin m ≃ Fin k) → m = k) (e : Fin (m + 1) ≃ Fin (n + 1)) : m + 1 = n + 1 := by
  have h : m = n := ih n (TextII.smallerFinEquiv m n e)
  exact congrArg Nat.succ h
```

</details>

## 第15問　帰納段階

`Fin (m+1)` は空ではありません。n が0なら矛盾し、後続なら前問の定理を適用します。

```lean
example (m : ℕ) (ih : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n) : ∀ n : ℕ, (Fin (m + 1) ≃ Fin n) → m + 1 = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
右側が空なら、左側の番号 0 の行き先がない。そこで右側の個数を k+1 と書ける。両側から対応する一組を除くと帰納法の仮定が使え、m = k から結論が従う。

### Lean での証明

```lean
example (m : ℕ) (ih : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n) : ∀ n : ℕ, (Fin (m + 1) ≃ Fin n) → m + 1 = n := by
  intro n e
  cases n
  exact Fin.elim0 (e 0)
  exact TextII.finSizeSuccSucc m _ ih e
```

</details>

## 第16問　要素数の一意性

`revert m` で m をゴールの全称量化に戻してから、`apply TextII.natInduction` で二つの目標を作ります。基底と帰納段階には直前の補題を使えます。

```lean
example (m : ℕ) : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
m について帰納する。m = 0 なら空集合に対応する集合は空である。m+1 個のときは相手も空でなく、対応する一組を除けば m 個の場合に戻る。残りの個数が等しいので元の個数も等しい。

### Lean での証明

```lean
example (m : ℕ) : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n := by
  revert m
  apply TextII.natInduction
  exact TextII.finSizeZero
  exact TextII.finSizeStep
```

</details>

## 第17問　二つの番号付けの個数は等しい

`u : Fin m ≃ α` と `v : Fin n ≃ α` を合成し、`Fin m ≃ Fin n` を作ります。

```lean
example {α : Type*} (m n : ℕ) (u : Fin m ≃ α) (v : Fin n ≃ α) : m = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
同じ型への二つの番号付けの一方を逆にたどると、二つの番号の型の間に全単射ができます。したがって番号の個数は一致します。

### Lean での証明

```lean
example {α : Type*} (m n : ℕ) (u : Fin m ≃ α) (v : Fin n ≃ α) : m = n := by
  exact TextII.finEquivSize m n (u.trans v.symm)
```

</details>

## 第18問　既存定理による要素数の一致

要素数の一意性の数学的な証明を済ませたので、Mathlibの既存定理を利用する別解も学びます。

```lean
example {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) : Fintype.card α = Fintype.card β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
有限な二つの型の間の全単射は、一方の元を一つずつ数える順序を他方へ移す。重複も漏れもないから両者の元の個数は一致する。これを表すのが `Fintype.card_congr` である。

### Lean での証明

```lean
example {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) : Fintype.card α = Fintype.card β := by
  exact Fintype.card_congr e
```

</details>

## 第19問　部分集合の包含写像は単射

S から全体への包含写像は常に単射です。有限集合では、届かない元が一つあるだけで要素数に厳密な差が生じます。

集合 S を型として使用すると、元と所属証明を持つ部分型になります。

```lean
example {α : Type*} (S : Set α) : Function.Injective (TextII.inclusion S) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
包含写像は各元の値を保ちます。写した後に値が等しければ、もとの部分集合の元としても等しいので単射です。

### Lean での証明

```lean
example {α : Type*} (S : Set α) : Function.Injective (TextII.inclusion S) := by
  intro x y h
  apply Subtype.ext
  exact h
```

</details>

## 第20問　有限集合の部分集合は有限

有限型 α への単射を使って S の有限性を示します。講座と同様、この性質の帰納法ではなく既存の有限型の理論を利用します。

```lean
example {α : Type*} [Finite α] (S : Set α) : Finite S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
部分集合 S の元から所属の証明を取り去り、元の値を全体の中で読む写像を考える。値が同じなら S の元としても同じなので単射である。有限な全体の中で別々の場所を占める元は有限個しかない。

### Lean での証明

```lean
example {α : Type*} [Finite α] (S : Set α) : Finite S := by
  exact Finite.of_injective (TextII.inclusion S) (TextII.inclusionInjective S)
```

</details>

## 第21問　部分集合の要素数は元の集合以下

S から全体への包含写像は常に単射です。有限集合では、届かない元が一つあるだけで要素数に厳密な差が生じます。

`Fintype α` と `Fintype S` は両方の列挙データです。

```lean
example {α : Type*} [Fintype α] (S : Set α) [Fintype S] : Fintype.card S ≤ Fintype.card α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
部分集合の元は、包含写像で元の集合の異なる元に対応します。有限の場合、この単射から要素数の不等式が従います。

### Lean での証明

```lean
example {α : Type*} [Fintype α] (S : Set α) [Fintype S] : Fintype.card S ≤ Fintype.card α := by
  exact Fintype.card_le_of_injective (TextII.inclusion S) (TextII.inclusionInjective S)
```

</details>

## 第22問　真部分集合の包含写像は全射でない

S から全体への包含写像は常に単射です。有限集合では、届かない元が一つあるだけで要素数に厳密な差が生じます。

`S ≠ Set.univ` は S が型全体の真部分集合であることを表します。

```lean
example {α : Type*} (S : Set α) (hS : S ≠ Set.univ) : ¬ Function.Surjective (TextII.inclusion S) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
真部分集合の外には少なくとも一つ元が残ります。その元には包含写像による原像がないため、この写像は全射になりません。

### Lean での証明

```lean
example {α : Type*} (S : Set α) (hS : S ≠ Set.univ) : ¬ Function.Surjective (TextII.inclusion S) := by
  intro hs
  apply hS
  apply Set.ext
  intro x
  constructor
  intro hx
  exact True.intro
  intro hx
  rcases hs x with ⟨y, hy⟩
  rw [← hy]
  exact y.property
```

</details>

## 第23問　真部分集合の要素数は真に小さい

S から全体への包含写像は常に単射です。有限集合では、届かない元が一つあるだけで要素数に厳密な差が生じます。

包含写像は単射かつ非全射です。

```lean
example {α : Type*} [Fintype α] (S : Set α) [Fintype S] (hS : S ≠ Set.univ) : Fintype.card S < Fintype.card α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有限集合の真部分集合からの包含写像は単射ですが、取りこぼす元があります。したがって真部分集合の要素数は厳密に小さくなります。

### Lean での証明

```lean
example {α : Type*} [Fintype α] (S : Set α) [Fintype S] (hS : S ≠ Set.univ) : Fintype.card S < Fintype.card α := by
  apply Fintype.card_lt_of_injective_not_surjective (TextII.inclusion S)
  exact TextII.inclusionInjective S
  exact TextII.inclusionNotSurj S hS
```

</details>

## 第24問　番号の部分集合の番号付け

部分集合の有限性、全単射による番号付け、要素数比較をまとめます。ここは講座と同様に既存の有限型の定理を利用する形式化です。

```lean
example (n : ℕ) (T : Set (Fin n)) : ∃ m : ℕ, Nonempty (Fin m ≃ T) ∧ m ≤ n ∧ (T ≠ Set.univ → m < n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
番号の一部だけを選んでも、それらには新しく連続した番号を振れます。一つでも元の番号を除けば、必要な番号の数は n 未満です。

### Lean での証明

```lean
example (n : ℕ) (T : Set (Fin n)) : ∃ m : ℕ, Nonempty (Fin m ≃ T) ∧ m ≤ n ∧ (T ≠ Set.univ → m < n) := by
  letI : Finite T := TextII.subsetFinite T
  letI : Fintype T := Fintype.ofFinite T
  refine ⟨Fintype.card T, ⟨(Fintype.equivFin T).symm⟩, ?_, ?_⟩
  have hle := TextII.subsetCardLe T
  simp only [Fintype.card_fin] at hle
  exact hle
  intro hT
  have hlt := TextII.subsetCardLt T hT
  simp only [Fintype.card_fin] at hlt
  exact hlt
```

</details>

## 第25問　終域を像に変更した写像は全射

第16回の `TextII.toRange` を再利用します。元の写像 f 自体が全射である必要はありません。

```lean
example {α β : Type*} (f : α → β) : Function.Surjective (TextII.toRange f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
終域を像に絞ると、そこに属することの証明から原像を取り出せます。このため元の写像に全射性を仮定する必要はありません。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) : Function.Surjective (TextII.toRange f) := by
  intro y
  rcases y.property with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  apply Subtype.ext
  exact ha
```

</details>

## 第26問　有限集合の像は有限

S から全体への包含写像は常に単射です。有限集合では、届かない元が一つあるだけで要素数に厳密な差が生じます。

終域 β は無限でも構いません。

```lean
example {α β : Type*} [Finite α] (f : α → β) : Finite (Set.range f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
定義域の有限個の元をすべて並べ、各元に f を作用させる。像の元には必ず原像があるから、この有限のリストで像を尽くせる。異なる入力が同じ値を取っても結論は変わらない。

### Lean での証明

```lean
example {α β : Type*} [Finite α] (f : α → β) : Finite (Set.range f) := by
  exact Finite.of_surjective (TextII.toRange f) (TextII.toRangeSurjective f)
```

</details>

## 第27問　有限集合は真部分集合と全単射にならない

S から全体への包含写像は常に単射です。有限集合では、届かない元が一つあるだけで要素数に厳密な差が生じます。

全単射があると仮定すると要素数が等しくなり、真部分集合の狭義不等式と矛盾します。

```lean
example {α : Type*} [Finite α] (S : Set α) (hS : S ≠ Set.univ) : ¬ Nonempty (α ≃ S) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
真部分集合 S には全体の少なくとも一つの元が欠ける。全体は有限なので S の要素数は全体より小さい。一方、全単射があれば両者の要素数は等しくなるから矛盾する。

### Lean での証明

```lean
example {α : Type*} [Finite α] (S : Set α) (hS : S ≠ Set.univ) : ¬ Nonempty (α ≃ S) := by
  intro h
  rcases h with ⟨e⟩
  letI : Fintype α := Fintype.ofFinite α
  letI : Finite S := TextII.subsetFinite S
  letI : Fintype S := Fintype.ofFinite S
  have hlt := TextII.subsetCardLt S hS
  have heq := Fintype.card_congr e
  omega
```

</details>

## 第28問　正の自然数を二倍する

`TextII.PosNat` は第4回で導入した正の自然数の型です。`doublePos` の正値性は `n.property` と `omega` で証明されています。

```lean
example (n : TextII.PosNat) : (TextII.doublePos n).val = 2 * n.val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の自然数を 2 倍しても正です。部分型の値として取り出せば、計算は通常の自然数の 2 倍と一致します。

### Lean での証明

```lean
example (n : TextII.PosNat) : (TextII.doublePos n).val = 2 * n.val := by
  rfl
```

</details>

## 第29問　終域を正の偶数全体に変更する

`positiveEvens` は正の自然数の部分集合です。`doubleToEvens n` の値は二重の部分型になっています。

```lean
example (n : TextII.PosNat) : (TextII.doubleToEvens n).val.val = 2 * n.val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2n は正で、しかも n の 2 倍なので偶数です。この二条件がそろえば、初めから正の偶数を終域に選べます。

### Lean での証明

```lean
example (n : TextII.PosNat) : (TextII.doubleToEvens n).val.val = 2 * n.val := by
  rfl
```

</details>

## 第30問　正の偶数への写像は単射

正の自然数を 2 倍すると正の偶数が並びます。どの集合を終域に取るとこの対応が全単射になるでしょうか。

二重の部分型の値を取り出し、自然数の二倍の等号から入力の等号を示します。

```lean
example : Function.Injective TextII.doubleToEvens := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2m = 2n なら m = n です。したがって正の自然数を 2 倍する操作は異なる入力を区別します。

### Lean での証明

```lean
example : Function.Injective TextII.doubleToEvens := by
  intro a b hab
  have heq : 2 * a.val = 2 * b.val := congrArg (fun y : TextII.positiveEvens => y.val.val) hab
  apply Subtype.ext
  omega
```

</details>

## 第31問　正の偶数への写像は全射

正の偶数の定義から証人を選び、二重の部分型の等号を二回 `Subtype.ext` で展開します。

```lean
example : Function.Surjective TextII.doubleToEvens := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の偶数は 2n と書けます。もとの数が正なので半分の n も正であり、定義域の中に原像が見つかります。

### Lean での証明

```lean
example : Function.Surjective TextII.doubleToEvens := by
  intro y
  rcases y.property with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hn.symm
```

</details>

## 第32問　正の自然数と正の偶数の全単射

正の自然数を 2 倍すると正の偶数が並びます。どの集合を終域に取るとこの対応が全単射になるでしょうか。

前二問の単射性と全射性を組み合わせます。

```lean
example : Function.Bijective TextII.doubleToEvens := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2 倍と半分にする操作が互いを打ち消します。正の偶数だけを集めても、正の自然数全体と一対一に対応できます。

### Lean での証明

```lean
example : Function.Bijective TextII.doubleToEvens := by
  constructor
  exact TextII.doubleEvensInjective
  exact TextII.doubleEvensSurjective
```

</details>

## 第33問　1 は正の偶数に属さない

正の自然数を 2 倍すると正の偶数が並びます。どの集合を終域に取るとこの対応が全単射になるでしょうか。

正の自然数1を反例にします。

```lean
example : TextII.posOne ∉ TextII.positiveEvens := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1 は正の自然数ですが、どの自然数を 2 倍しても 1 にはなりません。正の偶数の集合から漏れる具体的な元です。

### Lean での証明

```lean
example : TextII.posOne ∉ TextII.positiveEvens := by
  intro h
  rcases h with ⟨n, hn⟩
  change 1 = 2 * n.val at hn
  omega
```

</details>

## 第34問　正の偶数全体は真部分集合

正の自然数を 2 倍すると正の偶数が並びます。どの集合を終域に取るとこの対応が全単射になるでしょうか。

1が正の自然数でありながら正の偶数でないことを使います。

```lean
example : TextII.positiveEvens ≠ Set.univ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の偶数はすべて正の自然数であり、1 は含みません。したがってこの包含は真の包含です。

### Lean での証明

```lean
example : TextII.positiveEvens ≠ Set.univ := by
  intro h
  apply TextII.oneNotPositiveEven
  rw [h]
  exact Set.mem_univ TextII.posOne
```

</details>

## 第35問　Dedekind無限なら無限

Dedekind無限とは自分自身の真部分集合と全単射が存在することです。逆方向は選択に関する問題を含むので今回は証明しません。既存の `Infinite.of_injective_to_set` を使用し、公理依存性の検証は別途必要です。

```lean
example {α : Type*} (S : Set α) (hS : S ≠ Set.univ) (e : α ≃ S) : Infinite α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有限なら真部分集合の要素数は元より小さくなり、全単射の存在と矛盾します。真部分集合と全単射を持つ集合は無限です。

### Lean での証明

```lean
example {α : Type*} (S : Set α) (hS : S ≠ Set.univ) (e : α ≃ S) : Infinite α := by
  exact Infinite.of_injective_to_set hS e.injective
```

</details>

## 第36問　正の自然数全体は無限である

正の自然数を 2 倍すると正の偶数が並びます。どの集合を終域に取るとこの対応が全単射になるでしょうか。

正の偶数の真部分集合性と、二倍する写像の単射性を利用します。

```lean
example : Infinite TextII.PosNat := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の自然数全体は、2 倍写像によって真部分集合である正の偶数全体と全単射を持ちます。これが無限であることの証拠です。

### Lean での証明

```lean
example : Infinite TextII.PosNat := by
  exact Infinite.of_injective_to_set TextII.evensProper TextII.doubleToEvensBijective.1
```

</details>

## 第37問　三元集合と二元集合

有限集合から自分自身への写像では、一対一に割り当てて漏れを作ることはできません。自然数の後者写像と比べましょう。

三つの相異なる元を `Fin 3`、二つを `Fin 2` として表します。

```lean
example : ¬ Nonempty (Fin 3 ≃ Fin 2) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
全単射があると仮定すると、有限集合の要素数の一意性より 3 = 2 となる。これは不可能なので、三つの番号と二つの番号を一対一に過不足なく対応させることはできない。

### Lean での証明

```lean
example : ¬ Nonempty (Fin 3 ≃ Fin 2) := by
  intro h
  rcases h with ⟨e⟩
  have heq : (3 : ℕ) = 2 := TextII.finEquivSize 3 2 e
  norm_num at heq
```

</details>

## 第38問　任意の相異なる三元の要素数

第9回で利用した三元 `Finset` の要素数定理を再利用します。二元集合も同様に証明します。

```lean
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 ∧ ({a, b} : Finset α).card = 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
まず c だけの集合は 1 元である。b は c と異なるので、それを加えると 2 元になる。さらに a はそのどちらとも異なるので 3 元になる。同様に a と b だけなら 2 元である。

### Lean での証明

```lean
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 ∧ ({a, b} : Finset α).card = 2 := by
  constructor
  exact Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  exact Finset.card_pair_eq_two_iff.mpr hab
```

</details>

## 第39問　三元集合と二元集合の間に全単射はない

↥ は `Finset` をその元からなる型として使用する記法です。要素数の等号を `Finset.card` に書き換えます。

```lean
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ Nonempty (↥({a, b, c} : Finset α) ≃ ↥({a, b} : Finset α)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
全単射が存在すれば、その定義域と終域の要素数は等しい。しかし a, b, c は互いに異なるので、左は 3 元、右は 2 元である。これらの個数が異なることから矛盾する。

### Lean での証明

```lean
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ Nonempty (↥({a, b, c} : Finset α) ≃ ↥({a, b} : Finset α)) := by
  intro h
  rcases h with ⟨e⟩
  have heq := Fintype.card_congr e
  simp only [Fintype.card_coe] at heq
  have hc := TextII.triplePairCards a b c hab hac hbc
  rcases hc with ⟨h3, h2⟩
  omega
```

</details>

## 第40問　像へ制限しても単射

有限集合から自分自身への写像では、一対一に割り当てて漏れを作ることはできません。自然数の後者写像と比べましょう。

元の写像が単射なら、終域を像にしても単射性は維持されます。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : Function.Injective (TextII.toRange f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
像に値を取る写像で二つの値が等しいとする。所属の証明を忘れても値は等しいままであり、元の写像 f の出力が等しくなる。f の単射性から入力が一致する。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : Function.Injective (TextII.toRange f) := by
  intro a b hab
  apply hf
  exact congrArg (fun y : Set.range f => y.val) hab
```

</details>

## 第41問　像への全単射を作る

元の写像の単射性と像への全射性を組み合わせ、`Equiv.ofBijective` に渡します。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : Nonempty (α ≃ Set.range f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
終域を像に絞ると、像の定義からどの元にも原像がある。元の写像は単射で、この性質は終域を絞っても保たれる。よってこの写像は定義域から像への全単射となる。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : Nonempty (α ≃ Set.range f) := by
  have hb : Function.Bijective (TextII.toRange f) := ⟨TextII.toRangeInjective f hf, TextII.toRangeSurjective f⟩
  exact ⟨Equiv.ofBijective (TextII.toRange f) hb⟩
```

</details>

## 第42問　有限集合上の単射は全射

有限集合から自分自身への写像では、一対一に割り当てて漏れを作ることはできません。自然数の後者写像と比べましょう。

方針に従い、像が真部分集合だと仮定してこの性質に矛盾させます。有限型一般で証明します。

```lean
example {α : Type*} [Finite α] (f : α → α) (hf : Function.Injective f) : Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
単射 f は、終域を像に限れば全単射となる。もし全射でなければ、その像は全体の真部分集合になる。有限な全体からその真部分集合への全単射は存在しないから、像は全体に等しい。

### Lean での証明

```lean
example {α : Type*} [Finite α] (f : α → α) (hf : Function.Injective f) : Function.Surjective f := by
  apply (TextII.surjIffRangeUniv f).mpr
  by_contra hn
  exact TextII.noEquivProper (Set.range f) hn (TextII.toRangeEquiv f hf)
```

</details>

## 第43問　Fin n への適用

有限集合から自分自身への写像では、一対一に割り当てて漏れを作ることはできません。自然数の後者写像と比べましょう。

有限型一般について証明した定理を `Fin n` に適用します。

```lean
example (n : ℕ) (f : Fin n → Fin n) (hf : Function.Injective f) : Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`Fin n` は n 個の元を持つ有限な型である。同じ型への単射なので、有限集合上の単射が全射になるという結果を適用できる。n = 0 の場合も、取り残される元はない。

### Lean での証明

```lean
example (n : ℕ) (f : Fin n → Fin n) (hf : Function.Injective f) : Function.Surjective f := by
  exact TextII.finiteSelfSurjective f hf
```

</details>

## 第44問　補充：自然数の後続写像は単射

有限集合から自分自身への写像では、一対一に割り当てて漏れを作ることはできません。自然数の後者写像と比べましょう。

無限集合で有限集合の性質が失敗する例を扱います。`Nat.succ n` は n+1 です。

```lean
example : Function.Injective Nat.succ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの後続数が等しければ、その直前の自然数も等しくなります。したがって一つずつ番号をずらす操作は単射です。

### Lean での証明

```lean
example : Function.Injective Nat.succ := by
  intro a b hab
  omega
```

</details>

## 第45問　総仕上げ：自然数の後続写像は全射でない

有限集合から自分自身への写像では、一対一に割り当てて漏れを作ることはできません。自然数の後者写像と比べましょう。

自然数全体では単射だからといって全射であるとは限りません。0に到達できないことを示します。

```lean
example : ¬ Function.Surjective Nat.succ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自然数の後続は必ず 1 以上なので、0 には原像がありません。無限集合では自己単射が全射にならない例が生まれます。

### Lean での証明

```lean
example : ¬ Function.Surjective Nat.succ := by
  intro h
  rcases h 0 with ⟨a, ha⟩
  omega
```

</details>
