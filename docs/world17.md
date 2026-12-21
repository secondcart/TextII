# 第17回　有限集合と無限集合

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全45問。自分自身の真部分集合と一対一に対応できる集合は有限でしょうか。番号を一組ずつ減らす帰納法、部分集合と像の有限性、正の偶数との対応、自己写像の順に調べます。

第16・36・45問には紙の課題があります。Lean の解説と紙の課題の解答例は別々に開けます。[補助教材](../Test/World17Supplement.lean) では、これらの証明や第33問の別解を試し、`#print axioms` で公理への依存を確認できます。

## 第1問　Fin n の番号が満たす範囲

n 個のものに 0 から順に番号を振ると、最後の番号はどこまで許されますか。Lean の `i : Fin n` は自然数の値 `i.val` と、範囲に収まることの証明 `i.isLt` を持ちます。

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

第1問の範囲の条件で、n を 0 にすると何が起きますか。`Nonempty (Fin 0)` は、その条件を満たす番号が少なくとも一つ存在するという命題です。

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

空の場合も含めて、`Fin n` の有限性を Lean はどう認識するでしょうか。`Finite α` は有限だという命題で、`Fintype α` は全要素の列挙データを持つ型クラスです。`infer_instance` は、目標を満たす登録済みの情報を探します。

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

第3問で有限だと分かった番号の型には、何個の元がありますか。`Fintype.card` は列挙データから要素数を読み取ります。第13回で使った `Fintype.card_fin` を思い出しましょう。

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

型 α が有限だと分かっているとき、どの `Fin n` で番号を振れるでしょうか。`letI` でこの証明の間だけ列挙データを登録できます。`α ≃ β` は順逆両方の写像を備えた対応の型で、`Nonempty (α ≃ β)` はそのような対応が存在するという命題です。

```lean
example {α : Type*} [Finite α] : ∃ n : ℕ, Nonempty (α ≃ Fin n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有限であることから、重複も欠番もない番号付けの存在が分かります。この解答では `Fintype.ofFinite` で列挙データを取り出し、`Fintype.equivFin` で番号付けを一つ選びました。どちらも古典的選択を使う非計算的な構成です。

### Lean での証明

```lean
example {α : Type*} [Finite α] : ∃ n : ℕ, Nonempty (α ≃ Fin n) := by
  letI : Fintype α := Fintype.ofFinite α
  refine ⟨Fintype.card α, ?_⟩
  exact ⟨Fintype.equivFin α⟩
```

</details>

## 第6問　対応する元を除く：順方向の値

全単射 e から、入力 p と出力 `e p` の組を取り除きます。残った入力が `e p` に写ってしまうことはありますか。`x.property` は x が残った側の元である証明です。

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

第6問の対応を逆にたどってみましょう。出力が `e p` と異なるのに、`e.symm` で p に戻ることはありますか。`e.apply_symm_apply y` は `e (e.symm y) = y` を表します。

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
  have heq : e (e.symm y.val) = e p := congrArg e h
  rw [e.apply_symm_apply] at heq
  exact y.property heq
```

</details>

## 第8問　一組を除いた全単射の値

第6・7問で、除いた元にぶつからないことを両方向で確かめました。残りの元を対応させる `TextII.removePair e p` では、各入力に対する出力の値は変わるでしょうか。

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

第8問の写像で残った入力 x を送り、その結果を逆写像で戻します。部分型の等号を `Subtype.ext` で値の等号に直すと、元の全単射のどの性質が使えますか。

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

今度は残った出力 y から逆向きに出発します。第9問とは写像の順序が逆です。y に戻ることを保証するのはどちらの逆写像条件でしょうか。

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

番号を途中で一つ抜いた後、隙間のない番号をどう振り直せますか。`finSuccAboveEquiv p` は p を飛ばす向きの対応です。詰め直すときはその逆写像を使います。

```lean
example (n : ℕ) (p : Fin (n + 1)) : Nonempty (Fin n ≃ {x : Fin (n + 1) // x ≠ p}) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どの番号を一つ抜いても、残りには 0 から n 未満の番号を振り直せます。例えば 0、1、2、3 から 1 を除くと、残った 0、2、3 に順に 0、1、2 を対応させます。

### Lean での証明

```lean
example (n : ℕ) (p : Fin (n + 1)) : Nonempty (Fin n ≃ {x : Fin (n + 1) // x ≠ p}) := by
  exact ⟨finSuccAboveEquiv p⟩
```

</details>

## 第12問　帰納法：一つ小さい全単射

第8問の「一組を除く」操作と、第11問の「番号を振り直す」操作を結び付けましょう。`Fin.last m` を除くと、相手からはどの番号を除きますか。`e.trans d` は e の後に d を使う合成です。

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

個数の一意性を、左側が空の場合から調べます。第2問の結果から、右側に元があると全単射のどちらの向きで困るでしょうか。

```lean
example : ∀ n : ℕ, (Fin 0 ≃ Fin n) → 0 = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
n が正なら、例えば右側の番号 0 を逆写像で戻すと `Fin 0` の元が得られます。第2問よりそのような元は存在しないので、n は 0 です。

### Lean での証明

```lean
example : ∀ n : ℕ, (Fin 0 ≃ Fin n) → 0 = n := by
  intro n e
  cases n
  rfl
  exact Fin.elim0 (e.symm 0)
```

</details>

## 第14問　両方の個数が正の場合

両側に番号があるとき、第12問の小さな全単射に帰納法の仮定 `ih` を使えるでしょうか。`ih` の相手の個数 k は自由に指定できます。

```lean
example (m n : ℕ) (ih : ∀ k : ℕ, (Fin m ≃ Fin k) → m = k) (e : Fin (m + 1) ≃ Fin (n + 1)) : m + 1 = n + 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
対応する一組を除いて番号を詰めると、`Fin m` と `Fin n` の間の全単射が残ります。帰納法の仮定から `m = n` です。両辺に 1 を足すと、求める等式が得られます。

### Lean での証明

```lean
example (m n : ℕ) (ih : ∀ k : ℕ, (Fin m ≃ Fin k) → m = k) (e : Fin (m + 1) ≃ Fin (n + 1)) : m + 1 = n + 1 := by
  have h : m = n := ih n (TextII.smallerFinEquiv m n e)
  exact congrArg Nat.succ h
```

</details>

## 第15問　帰納段階

第14問で扱わなかった場合が一つあります。左側が空でないとき、右側の個数 n についてどんな場合分けをすればすべてを扱えますか。

```lean
example (m : ℕ) (ih : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n) : ∀ n : ℕ, (Fin (m + 1) ≃ Fin n) → m + 1 = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
右側が空なら、左側の番号 0 に行き先がありません。したがって右側の個数は `k + 1` と書けます。第14問のように一組を取り除くと `m = k` が得られるので、もとの二つの個数も等しくなります。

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

第13問の基底と第15問の帰納段階をどうつなぎますか。`revert m` で m をゴールに戻し、「どんな n に対しても成り立つ」こと全体を m についての命題と見ます。`apply TextII.natInduction` で二つの段階に分けられます。

```lean
example (m : ℕ) : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
相手の個数 n を任意のままにして、m について帰納法を使います。m が 0 なら、全単射の相手も空です。左側が m + 1 個なら右側にも元があるので、対応する一組を取り除けます。帰納法の仮定から残りの個数は等しく、一組を戻しても等しいままです。

この証明では要素数の一致を述べる既存の定理を使わずに済みました。Lean で公理への依存をたどると、番号を詰める `finSuccAboveEquiv` を通じて `Classical.choice` が現れます。

### Lean での証明

```lean
example (m : ℕ) : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n := by
  revert m
  apply TextII.natInduction
  exact TextII.finSizeZero
  exact TextII.finSizeStep
```

</details>

### 紙で考える課題

4 羽の鳩がそれぞれ 3 つの巣のどれかに入ります。同じ巣に少なくとも 2 羽が入ることを説明してください。もし別々の巣に入れたら、使われた巣と鳩をどう番号付けできますか。第16問を使う際は、使われなかった巣がある場合も考えましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

**使われた巣だけを数えます。** 4 羽を 0、1、2、3 と番号付けします。巣にも左から順に番号を振りますが、空の巣は飛ばします。こうして番号を振った巣の数を m とすると、巣は全部で 3 つなので `m ≤ 3` です。

すべての鳩が別々の巣に入ったと仮定します。鳩の番号から、その鳩が入った巣の番号への写像は単射です。番号を振った巣には必ず鳩がいるので、この写像は全射でもあります。

したがって `Fin 4` と `Fin m` の間に全単射があります。第16問から `4 = m` となり、`m ≤ 3` に矛盾します。よって、ある巣に少なくとも 2 羽が入ります。

最初から `Fin 3` への全単射だとすると、空の巣がないことまで仮定してしまいます。使われた巣に行き先を絞ることで、空の巣がある場合も扱えます。これが鳩の巣原理の一例です。

</details>

## 第17問　二つの番号付けの個数は等しい

同じ型 α に二人が別々に番号を振りました。第16問を使うには、`u : Fin m ≃ α` と `v : Fin n ≃ α` のどちらを逆向きにたどりますか。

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

第16問で帰納法を使って示したことは、Mathlib の定理ではどう書けるでしょうか。今度は番号の型に限らず、列挙データを持つ任意の二つの型を比べます。

```lean
example {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) : Fintype.card α = Fintype.card β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
一方の元に順に付けた番号を、全単射を通して他方の元に移します。単射なので同じ元に二つの番号が付かず、全射なので番号のない元もありません。第17問の一意性から個数は一致します。これを一度に使えるのが `Fintype.card_congr` です。

### Lean での証明

```lean
example {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) : Fintype.card α = Fintype.card β := by
  exact Fintype.card_congr e
```

</details>

## 第19問　部分集合の包含写像は単射

部分集合 S から全体へ戻すとき、違う二つの元が同じ値になるでしょうか。`TextII.inclusion S` は部分型の元から所属証明を外し、値だけを返します。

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

第19問の包含写像の行き先が有限なら、出発点の S も有限と言えるでしょうか。単射を通して、どちらの側に有限性を移せるか考えましょう。

```lean
example {α : Type*} [Finite α] (S : Set α) : Finite S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
部分集合 S の元を全体の中の同じ値に送ります。値が同じなら S の元としても等しいので、この写像は単射です。有限な全体の中で異なる場所を占められる元は有限個です。したがって S も有限です。

### Lean での証明

```lean
example {α : Type*} [Finite α] (S : Set α) : Finite S := by
  exact Finite.of_injective (TextII.inclusion S) (TextII.inclusionInjective S)
```

</details>

## 第21問　部分集合と全体の要素数を比べる

第20問では有限性だけを確かめました。`[Fintype α]` と `[Fintype S]` があって両方を数えられるとき、包含写像からどの向きの不等式が得られますか。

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

包含写像が全射なら、全体の任意の元について何が言えますか。`hS : S ≠ Set.univ` と矛盾することを、有限性を仮定せずに示します。

```lean
example {α : Type*} (S : Set α) (hS : S ≠ Set.univ) : ¬ Function.Surjective (TextII.inclusion S) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
もし包含写像が全射なら、任意の x が S のある元の値です。したがって x 自身も S に属します。外延性から `S = Set.univ` となり、真部分集合だという仮定に矛盾します。

### Lean での証明

```lean
example {α : Type*} (S : Set α) (hS : S ≠ Set.univ) : ¬ Function.Surjective (TextII.inclusion S) := by
  intro hs
  apply hS
  ext x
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

第21問の不等号から等号の場合を除くには、第22問で分かったことをどう使えばよいでしょうか。包含写像の二つの性質を組み合わせます。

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

## 第24問　選んだ番号を振り直す

`Fin n` の番号をいくつか選んで T とします。選んだ番号が飛び飛びでも、欠番なく振り直せますか。第5問の番号付けと第21・23問の比較を一つにまとめます。

```lean
example (n : ℕ) (T : Set (Fin n)) : ∃ m : ℕ, Nonempty (Fin m ≃ T) ∧ m ≤ n ∧ (T ≠ Set.univ → m < n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
選んだ番号には欠番があっても、新しく振り直した番号の個数は n 以下です。もとの番号を一つでも除けば n 未満です。列挙と番号付けには、第5問と同じく古典的選択を使う `Fintype.ofFinite` と `Fintype.equivFin` を用いました。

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

第16回の `TextII.toRange f` は f の行き先を像に絞った写像です。像の元 y が持つ `y.property` を読むと、原像について何が分かりますか。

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

有限個の入力を無限の集合へ送っても、像は有限でしょうか。第25問の全射の定義域と終域に注目して、第20問で使った単射の場合と比べます。

```lean
example {α β : Type*} [Finite α] (f : α → β) : Finite (Set.range f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
定義域の有限個の元をすべて並べ、それぞれに f を作用させます。像のどの元にも原像があるので、この有限のリストで像を尽くせます。異なる入力が同じ値を取る場合は、重複を除けば済みます。

### Lean での証明

```lean
example {α β : Type*} [Finite α] (f : α → β) : Finite (Set.range f) := by
  exact Finite.of_surjective (TextII.toRange f) (TextII.toRangeSurjective f)
```

</details>

## 第27問　有限集合は真部分集合と全単射にならない

第23問の厳密な不等式と第18問の等式は同時に成り立つでしょうか。有限な型から真部分集合への全単射を仮定して、二通りに要素数を比べます。

```lean
example {α : Type*} [Finite α] (S : Set α) (hS : S ≠ Set.univ) : ¬ Nonempty (α ≃ S) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
全体が有限なら、第23問から真部分集合 S の要素数は全体より小さくなります。一方、全単射があれば第18問から両者の要素数は一致するので矛盾します。Lean では、二つの型を数えるために `Fintype.ofFinite` で古典的選択を使って列挙データを取り出しました。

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

第27問では有限性がどこで必要でしたか。第4回の正の自然数 `TextII.PosNat` を例に調べます。まず `TextII.doublePos` で 2 倍した値を、通常の自然数として読みましょう。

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

第28問と同じ計算で、終域を正の偶数全体 `TextII.positiveEvens` に絞ると、値の取り出し方はどう変わりますか。`y : TextII.positiveEvens` なら、内側の `↑y` は正の自然数 `y.val`、外側まで含む `↑↑y` は自然数 `y.val.val` です。

```lean
example (n : TextII.PosNat) : (TextII.doubleToEvens n).val.val = 2 * n.val := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二重の部分型から所属の証明を一つずつ外すと、2 倍した自然数が残ります。第8回の `↑↑n` は最後に実数に変換していましたが、ここで最後に得る値の型は `ℕ` です。

### Lean での証明

```lean
example (n : TextII.PosNat) : (TextII.doubleToEvens n).val.val = 2 * n.val := by
  rfl
```

</details>

## 第30問　正の偶数への写像は単射

第29問で二重の部分型から値を取り出しました。出力が等しいとき、自然数の等式から二つの入力が等しいことをどう示せますか。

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
  have hpos := congrArg Subtype.val hab
  have heq : 2 * a.val = 2 * b.val := congrArg Subtype.val hpos
  apply Subtype.ext
  omega
```

</details>

## 第31問　正の偶数への写像は全射

第30問では同じ出力の原像が高々一つだと分かりました。正の偶数 y の所属条件 `y.property` を開くと、少なくとも一つあることも分かりますか。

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

第30・31問の結果から、各正の偶数に対応する入力は何個あると言えますか。二つの結果を `Function.Bijective` の証明にまとめます。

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

## 第33問　正の偶数から漏れる元を探す

第32問では、終域を正の偶数に絞りました。正の自然数全体に戻すと、そこから漏れる元を一つ挙げられますか。`TextII.PosNat` の元は、自然数と正である証明の組です。

```lean
example : ∃ x : TextII.PosNat, x ∉ TextII.positiveEvens := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
例えば 1 は正の自然数です。これが正の偶数なら `1 = 2 * n.val` となりますが、自然数を 2 倍して 1 にはできません。ほかの正の奇数を選んでも同じ結論が得られます。

### Lean での証明

```lean
example : ∃ x : TextII.PosNat, x ∉ TextII.positiveEvens := by
  refine ⟨⟨1, by decide⟩, ?_⟩
  intro h
  rcases h with ⟨n, hn⟩
  change 1 = 2 * n.val at hn
  omega
```

</details>

## 第34問　正の偶数全体は真部分集合

第33問で見つけた元を使って、正の偶数全体と `Set.univ` を区別しましょう。二つの集合が等しければ、その元はどちらに属するでしょうか。

```lean
example : TextII.positiveEvens ≠ Set.univ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第33問の元は全体集合に属し、正の偶数全体には属しません。この違いだけで二つの集合を区別できるので、どの反例を選んだかは使いません。例に挙げた 1 は、正の自然数の型では `TextII.posOne` とも書けます。

### Lean での証明

```lean
example : TextII.positiveEvens ≠ Set.univ := by
  intro h
  rcases TextII.existsNonEven with ⟨x, hx⟩
  apply hx
  rw [h]
  exact Set.mem_univ x
```

</details>

## 第35問　Dedekind 無限なら無限

自分自身の真部分集合との全単射を持つ集合を **Dedekind 無限** といいます。第27問の結果から、こうした集合が有限だとすると何が起きますか。ここでは真部分集合への単射だけで十分だという定理を使います。

```lean
example {α : Type*} (S : Set α) (hS : S ≠ Set.univ) (e : α ≃ S) : Infinite α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
全体が有限なら、真部分集合との全単射は第27問に反します。したがって Dedekind 無限なら無限です。逆向きはここでは扱いません。

Lean の `Infinite.of_injective_to_set` は単射性だけでこの結論を導きます。`#print axioms TextII.dedekindInfinite` で調べると、この補題を通じて `propext`、`Classical.choice`、`Quot.sound` に依存しています。

### Lean での証明

```lean
example {α : Type*} (S : Set α) (hS : S ≠ Set.univ) (e : α ≃ S) : Infinite α := by
  exact Infinite.of_injective_to_set hS e.injective
```

</details>

## 第36問　正の自然数全体の無限性

第32問の全単射性と第34問の真部分集合の証明から、第35問をどう使えますか。`Function.Bijective f` は f が全単射であるという命題です。証明 `hf : Function.Bijective f` から逆写像をそのまま取り出すことはできません。`Equiv.ofBijective f hf` を使うと、逆写像を備えた対応が得られます。

```lean
example : Infinite TextII.PosNat := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2 倍写像は正の自然数全体から、その真部分集合である正の偶数全体への全単射です。したがって正の自然数全体は Dedekind 無限であり、第35問から無限です。

紙では正の偶数を半分にする逆写像を直接書けます。今回の Lean の解答は、全単射性の証明から `Equiv.ofBijective` が古典的選択で逆写像を作る方法を使いました。

### Lean での証明

```lean
example : Infinite TextII.PosNat := by
  apply TextII.dedekindInfinite TextII.positiveEvens
  exact TextII.evensProper
  exact Equiv.ofBijective TextII.doubleToEvens TextII.doubleToEvensBijective
```

</details>

### 紙で考える課題

ヒルベルトのホテルには 0、1、2、… と番号の付いた部屋があり、満室です。全員に一つ先の部屋へ移ってもらうと、新しい客をどこに案内できますか。この移動の行き先を集合で表し、逆写像を書いて、自然数全体が Dedekind 無限であることを説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

部屋 n の客を部屋 n + 1 へ移します。新しい客には空いた **0 号室** を案内できます。

| 移動前の部屋 n | 0 | 1 | 2 | 3 | … |
| --- | --- | --- | --- | --- | --- |
| 移動後の部屋 n + 1 | 1 | 2 | 3 | 4 | … |

移動後に元の客が使う部屋の集合は `S = {1, 2, 3, …}` です。`f : ℕ → S` を `f(n) = n + 1`、`g : S → ℕ` を `g(m) = m − 1` とします。どの自然数 n でも `g(f(n)) = n` で、S の元 m は正なので `f(g(m)) = m` です。

これで ℕ と S が全単射で結ばれました。S は 0 を含まない真部分集合ですから、ℕ は Dedekind 無限です。終域を ℕ に戻すと、この移動は全射ではなくなります。

</details>

## 第37問　Fin 3 と Fin 2 の間に全単射はない

第36問で見た現象は、三つの番号とそのうち二つの番号でも起こりますか。第16問で証明した個数の一意性に戻りましょう。

```lean
example : ¬ Nonempty (Fin 3 ≃ Fin 2) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`Fin 3` と `Fin 2` の間に全単射があると仮定します。第16問から 3 = 2 が従います。これは矛盾なので、三つの番号と二つの番号を過不足なく一対一に対応させることはできません。

### Lean での証明

```lean
example : ¬ Nonempty (Fin 3 ≃ Fin 2) := by
  intro h
  rcases h with ⟨e⟩
  have heq : (3 : ℕ) = 2 := TextII.finEquivSize 3 2 e
  norm_num at heq
```

</details>

## 第38問　三元集合と二元集合の要素数

第37問の番号を a、b、c という名前に替えます。`Finset` は重複を数えないので、三つ、二つと数えるためにどの相異なる条件が必要でしょうか。

```lean
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 ∧ ({a, b} : Finset α).card = 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
まず c だけの集合に b を加えます。b は c と異なるので、元は二つになります。さらに a はどちらとも異なるので、加えると三つになります。同様に、a と b だけなら二つです。

### Lean での証明

```lean
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 ∧ ({a, b} : Finset α).card = 2 := by
  constructor
  exact Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  exact Finset.card_pair_eq_two_iff.mpr hab
```

</details>

## 第39問　三元集合と二元集合の間に全単射はない

第38問で得た二つの個数を、全単射が存在しない証明にどう使えますか。`↥S` は有限集合 S をその元からなる型として読む記法です。`Fintype.card_coe` で型の要素数を集合の要素数に直せます。

```lean
example {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ Nonempty (↥({a, b, c} : Finset α) ≃ ↥({a, b} : Finset α)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
全単射があれば第18問から二つの有限集合の要素数は一致します。第38問で求めた個数を代入すると 3 = 2 となり矛盾します。したがって全単射は存在しません。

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

第25問で、終域を像に限ると全射になることを示しました。元の f が単射なら、その性質も保たれるでしょうか。像の元の等式から値の等式を取り出してみましょう。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : Function.Injective (TextII.toRange f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
終域を像に限った写像で、二つの出力が等しいとします。所属の証明を外しても値は等しいので、もとの f でも二つの出力は等しくなります。f が単射であることから入力は一致します。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : Function.Injective (TextII.toRange f) := by
  intro a b hab
  apply hf
  exact congrArg Subtype.val hab
```

</details>

## 第41問　像への全単射を作る

第40問の単射性と第25問の全射性を合わせると、定義域と像の間にどんな対応ができますか。第36問で使った `Equiv.ofBijective` の出番です。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : Nonempty (α ≃ Set.range f) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
像の元には必ず原像があり、f は単射なのでその原像は一つに決まります。したがって定義域と像の間には全単射があります。Lean では第36問と同様に `Equiv.ofBijective` を使います。原像が一意でも、この定義が逆写像を取り出すときには古典的選択を使います。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) : Nonempty (α ≃ Set.range f) := by
  have hb : Function.Bijective (TextII.toRange f) := ⟨TextII.toRangeInjective f hf, TextII.toRangeSurjective f⟩
  exact ⟨Equiv.ofBijective (TextII.toRange f) hb⟩
```

</details>

## 第42問　有限集合上の単射は全射

有限な型の自己写像 f が単射だとします。もし像が真部分集合なら、第41問で得た対応は第27問のどの結論と矛盾するでしょうか。

```lean
example {α : Type*} [Finite α] (f : α → α) (hf : Function.Injective f) : Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
単射 f の終域を像に限ると、第41問から定義域と像の間に全単射ができます。もし像が全体と異なれば、有限な型とその真部分集合との全単射になり、第27問に矛盾します。したがって像は全体に等しく、f は全射です。

ここでは `by_contra` で排中律を使って像の等号を示しました。さらに、第27・41問を通じて古典的選択を使っています。

### Lean での証明

```lean
example {α : Type*} [Finite α] (f : α → α) (hf : Function.Injective f) : Function.Surjective f := by
  apply (TextII.surjIffRangeUniv f).mpr
  by_contra hn
  exact TextII.noEquivProper (Set.range f) hn (TextII.toRangeEquiv f hf)
```

</details>

## 第43問　Fin n の自己単射は全射

第42問の型を `Fin n` にすると、有限性の証明を自分で渡す必要はありますか。第3問で Lean が見つけた型クラスの情報を思い出してください。

```lean
example (n : ℕ) (f : Fin n → Fin n) (hf : Function.Injective f) : Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`Fin n` は n 個の元を持つ有限な型です。出発点と行き先が同じ型なので、第42問を適用できます。n が 0 の場合も、行き先に取り残される元はありません。Lean の証明は第42問で使った排中律と古典的選択を引き継ぎます。

### Lean での証明

```lean
example (n : ℕ) (f : Fin n → Fin n) (hf : Function.Injective f) : Function.Surjective f := by
  exact TextII.finiteSelfSurjective f hf
```

</details>

## 第44問　自然数の後続写像は単射

第43問の `Fin n` から自然数全体に移ります。後続写像 `Nat.succ n = n + 1` で、二つの入力が同じ出力になることはありますか。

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

## 第45問　自然数の後続写像は全射でない

第44問で後続写像は単射だと分かりました。第42問の結論も成り立つでしょうか。後続写像では届かない自然数を探しましょう。

```lean
example : ¬ Function.Surjective Nat.succ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どの自然数の後続も 1 以上なので、0 には原像がありません。第44問と合わせると、自然数の後続写像は単射でありながら全射ではありません。第42問で全体が有限だという仮定が効いていたことが分かります。

### Lean での証明

```lean
example : ¬ Function.Surjective Nat.succ := by
  intro h
  rcases h 0 with ⟨a, ha⟩
  omega
```

### 第17回のまとめ

#### 数え方を変えても個数は同じ
`Fin m` と `Fin n` の間に全単射があれば、対応する一組を取り除いて番号を詰め直せます。空の場合を出発点に帰納法を使い、`m = n` を示しました。同じ集合に二通りの番号を振っても個数は変わりません。

#### 部分集合と像の有限性
部分集合から全体への包含写像は単射です。全体が有限なら部分集合も有限で、真部分集合の要素数は全体より小さくなります。一方、定義域から像への写像は全射です。定義域が有限なら、終域が無限でも像は有限です。

#### 真部分集合と対応できるとき
正の自然数を 2 倍すると、正の偶数全体と一対一に対応します。正の偶数は真部分集合なので、正の自然数全体は Dedekind 無限です。有限なら要素数が等しいことと小さいことが同時に起きてしまいます。これが冒頭の問いに対する答えです。

#### 自己写像と取り残される元
有限集合の自己単射は、全体と像の間に全単射を作ります。像が真部分集合になることはできないので、全射でもあります。自然数の後続写像は単射ですが、0 に届きません。終域を正の自然数に絞ると、同じ規則で全単射になります。

#### 排中律と古典的選択
第42問では `by_contra` で排中律を使いました。第5・24・27問の `Fintype.ofFinite` は列挙データを、第36・41問の `Equiv.ofBijective` は逆写像を得るために古典的選択を使います。第16・35問も、Lean で利用した補題を通して `Classical.choice` に依存します。これはこの実装が使う公理の記録で、同じ結論のすべての証明に選択公理が必要だという意味ではありません。

次に学べるのは第18回「濃度と全単射」です。

</details>

### 紙で考える課題

有限集合の自己写像が全射なら単射でもあることを、第42問を使って説明してください。さらに自然数全体では、全射でありながら単射ではない自己写像を一つ作り、両方の性質を確かめてください。

<details>
<summary>紙の課題の解答例を開く</summary>

**有限の場合**　有限集合 A の全射 `f : A → A` を考えます。各 y について原像を一つずつ選び、それを `g(y)` と書きます。有限個の選択で済み、`f(g(y)) = y` です。A が空なら g は空写像です。

`g(y) = g(z)` に f を作用させると `y = z` なので、g は単射です。第42問を **g に** 適用すると g は全射でもあります。したがって任意の x を `x = g(y)` と書けて、`g(f(x)) = g(f(g(y))) = g(y) = x` です。`f(x) = f(x′)` に g を作用させれば `x = x′` となるので、f は単射です。

[補助教材](../Test/World17Supplement.lean) の Lean の証明では、第14回の `TextII.inverseOfSurj` で g を作っています。この実装は古典的選択を使います。

**自然数の場合**　`p(0) = 0`、`p(n + 1) = n` と定めます。任意の自然数 y に対して `p(y + 1) = y` なので全射です。一方、`p(0) = p(1) = 0` なので単射ではありません。Lean の自然数の引き算なら `p(n) = n - 1` と一つの式で書けます。

</details>
