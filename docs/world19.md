# 第19回　可算集合

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全56問。整数に番号を付け、次に二つの自然数を一つの番号にまとめます。最後に、分母ごとに有理数を並べる二つの方法を比べます。

第17・30・56問では、紙で考える課題とその解答例を、Lean の解説とは別に用意しました。[補助教材](../Test/World19Supplement.lean) では番号を元に戻す計算と、公理への依存を確かめられます。

第31・32問では、ゲームが `open scoped Classical` を設定しています。通常の Lean で試すときは、解答例の `classical` で同じ等号判定を使えます。ゲーム内でこの一行を入力する必要はありません。

## 第1問　可算性の定義

3 個しか元がない集合も、自然数を使って数えられるでしょうか。ここで「可算」は「高々可算」を意味し、番号を 0 から付けて、使わない番号が残っても構いません。

```lean
example (α : Type*) : Countable α ↔ ∃ f : α → ℕ, Function.Injective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Countable α` が求めるのは、異なる元には異なる番号が付くことです。`α → ℕ` の単射があればよいので、番号を余らせても、元が一つもなくても可算です。

### Lean での証明

```lean
example (α : Type*) : Countable α ↔ ∃ f : α → ℕ, Function.Injective f := by
  exact countable_iff_exists_injective α
```

</details>

## 第2問　有限型も可算である

第1問の条件を `Fin 3` で試しましょう。0、1、2 という値をそのまま番号にしたとき、違う元に同じ番号が付くことはありますか。

```lean
example : Countable (Fin 3) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Fin.val` は範囲の証明を除き、自然数の値を取り出します。二つの元の値が等しければ `Fin.ext` によって元が等しいので、番号の重複はありません。3 以上の番号は使いません。

### Lean での証明

```lean
example : Countable (Fin 3) := by
  apply (countable_iff_exists_injective (Fin 3)).mpr
  refine ⟨Fin.val, ?_⟩
  intro a b hab
  apply Fin.ext
  exact hab
```

</details>

## 第3問　単射による可算性

自分で番号付けを作る代わりに、すでに番号の付いた型 β に α を埋め込めるとします。β の番号を借りるとき、写像 f に単射性が必要なのはなぜでしょうか。

```lean
example {α β : Type*} [Countable β] (f : α → β) (hf : Function.Injective f) : Countable α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
β から自然数への単射 g を一つ取ります。二つの元に同じ番号が付けば、g の単射性から f による像が等しくなり、さらに f の単射性から元が一致します。したがって `g ∘ f` が α の番号付けになります。

### Lean での証明

```lean
example {α β : Type*} [Countable β] (f : α → β) (hf : Function.Injective f) : Countable α := by
  rcases Countable.exists_injective_nat β with ⟨g, hg⟩
  apply (countable_iff_exists_injective α).mpr
  refine ⟨g ∘ f, ?_⟩
  exact TextII.compInjective f g hf hg
```

</details>

## 第4問　可算集合の部分集合

第3問の写像として、部分集合の元から所属の証明を外す写像を使えますか。`S.Countable` は S を部分型として見たときの可算性です。

```lean
example {α : Type*} [Countable α] (S : Set α) : S.Countable := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`TextII.inclusion S` は S の元を同じ値のまま α に送る単射です。α の番号を変えずに S に引き継げるので、部分集合にも重複のない番号が付きます。

### Lean での証明

```lean
example {α : Type*} [Countable α] (S : Set α) : S.Countable := by
  exact TextII.countableOfInj (TextII.inclusion S) (TextII.inclusionInjective S)
```

</details>

## 第5問　可算無限性の定義

第2問では多くの番号が余りました。すべての自然数をちょうど一度ずつ使う対応があるとき、第18回の言葉で濃度をどう表せますか。

```lean
example (α : Type*) : TextII.CountablyInfinite α ↔ Nonempty (ℕ ≃ α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`TextII.CountablyInfinite α` は `TextII.SameSize ℕ α` と定義しました。両辺が定義によって一致するので `rfl` が使えます。有限型も許した第1問との違いは、全単射を求める点です。

### Lean での証明

```lean
example (α : Type*) : TextII.CountablyInfinite α ↔ Nonempty (ℕ ≃ α) := by
  rfl
```

</details>

## 第6問　可算かつ無限なら可算無限

可算な型 α が無限だとも分かっています。第18回の Schröder–Bernstein の定理に渡す二方向の単射を、どちらの仮定からそれぞれ得られますか。

```lean
example (α : Type*) [Countable α] [Infinite α] : TextII.CountablyInfinite α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
可算性から α を ℕ に、`Infinite.natEmbedding α` で ℕ を α に埋め込みます。二方向の単射から全単射を作り、`Equiv.ofBijective` で逆写像を備えた対応にします。この Lean の構成は古典的選択を使います。

### Lean での証明

```lean
example (α : Type*) [Countable α] [Infinite α] : TextII.CountablyInfinite α := by
  rcases Countable.exists_injective_nat α with ⟨f, hf⟩
  rcases TextII.schroederBernstein (Infinite.natEmbedding α) f (Infinite.natEmbedding α).injective hf with ⟨g, hg⟩
  exact ⟨Equiv.ofBijective g hg⟩
```

</details>

## 第7問　可算無限なら可算

第6問の結論から可算性だけを取り出します。与えられた対応は `ℕ ≃ α` です。番号を付けたいときは、どちら向きの写像を使いますか。

```lean
example (α : Type*) (h : TextII.CountablyInfinite α) : Countable α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`e : ℕ ≃ α` の逆向き `e.symm` は α の各元に自然数を割り当てます。異なる元には異なる番号が付くので、`Function.Injective.countable` を適用できます。

### Lean での証明

```lean
example (α : Type*) (h : TextII.CountablyInfinite α) : Countable α := by
  rcases h with ⟨e⟩
  exact Function.Injective.countable e.symm.injective
```

</details>

## 第8問　可算なら有限または可算無限

第2問の有限な例と第6問の無限な場合で、可算な型をすべて説明できるでしょうか。`letI` で、取り出した仮定を Lean の型クラスの推論に使えるようにします。

```lean
example (α : Type*) : Countable α ↔ Finite α ∨ TextII.CountablyInfinite α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
可算な型を有限か無限かで分けます。有限なら左の条件を満たし、無限なら第6問により可算無限です。逆に、有限型には有限個の番号を付けられます。可算無限なら第7問で可算性が従います。ここでは `finite_or_infinite` で有限性について場合分けしました。

### Lean での証明

```lean
example (α : Type*) : Countable α ↔ Finite α ∨ TextII.CountablyInfinite α := by
  constructor
  intro hc
  letI : Countable α := hc
  rcases finite_or_infinite α with hf | hi
  left
  exact hf
  right
  letI : Infinite α := hi
  exact TextII.countablyInfiniteOfCountable α
  intro h
  rcases h with hf | hi
  letI : Finite α := hf
  infer_instance
  exact TextII.countablyInfiniteCountable α hi
```

</details>

## 第9問　整数の番号は非負

第18回では整数に正の番号を付けました。今度は 0 も使います。正の z には `2 * z - 1`、それ以外には `-2 * z` を割り当てると、負の番号が生じないのはなぜでしょうか。

```lean
example (z : ℤ) : 0 ≤ TextII.intRankZ z := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の整数は 1 以上なので、その 2 倍から 1 を引いても正です。0 以下なら符号を変えて 2 倍すれば非負です。`0 < z` は整数の比較で判定できます。

### Lean での証明

```lean
example (z : ℤ) : 0 ≤ TextII.intRankZ z := by
  by_cases hz : 0 < z
  unfold TextII.intRankZ
  rw [ite_eq_left hz]
  omega
  unfold TextII.intRankZ
  rw [ite_eq_right hz]
  omega
```

</details>

## 第10問　整数の番号付けの具体例

第9問の番号を `Int.toNat` で自然数に直します。入力が −2 なら、どちらの式を使うでしょうか。計算してから Lean の判定と比べましょう。

```lean
example : TextII.intRank (-2) = 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
−2 は 0 以下なので、番号は `−2 × (−2) = 4` です。具体的な等式は `decide` で確かめられます。ここで計算しているのは整数から番号への向きです。

### Lean での証明

```lean
example : TextII.intRank (-2) = 4 := by
  decide
```

</details>

## 第11問　番号を整数に戻す

`Int.toNat` は負の値を 0 にします。それでも `TextII.intRank` の結果を整数に戻すと、第9問の式が復元できるのはなぜでしょうか。

```lean
example (z : ℤ) : (TextII.intRank z : ℤ) = TextII.intRankZ z := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
整数の番号が非負であることを第9問で示しました。そこで `Int.toNat_of_nonneg` を使えます。画面の `↑(TextII.intRank z)` は自然数の番号を整数に戻した値です。

### Lean での証明

```lean
example (z : ℤ) : (TextII.intRank z : ℤ) = TextII.intRankZ z := by
  unfold TextII.intRank
  exact Int.toNat_of_nonneg (TextII.intRankNonneg z)
```

</details>

## 第12問　整数の番号付けは単射

正と非正の二つの式から同じ番号が出ることはあるでしょうか。まず自然数に直す前の整数の式で、符号の組合せごとに調べます。

```lean
example : Function.Injective TextII.intRankZ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の入力からは奇数、0 以下の入力からは偶数が出るため、異なる枝では一致しません。同じ枝なら両辺から共通の項を消して元の整数が一致します。

### Lean での証明

```lean
example : Function.Injective TextII.intRankZ := by
  intro a b hab
  by_cases ha : 0 < a
  by_cases hb : 0 < b
  simp only [TextII.intRankZ, ite_eq_left ha, ite_eq_left hb] at hab
  omega
  simp only [TextII.intRankZ, ite_eq_left ha, ite_eq_right hb] at hab
  omega
  by_cases hb : 0 < b
  simp only [TextII.intRankZ, ite_eq_right ha, ite_eq_left hb] at hab
  omega
  simp only [TextII.intRankZ, ite_eq_right ha, ite_eq_right hb] at hab
  omega
```

</details>

## 第13問　自然数への番号付けは単射

第12問を使うには、自然数の番号が等しいという仮定をどの型の等式に移せばよいでしょうか。`(Nat.cast : ℕ → ℤ)` は自然数を整数として読む写像です。

```lean
example : Function.Injective TextII.intRank := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
両辺に同じ型変換を施し、第11問で整数の番号どうしの等式に戻します。第12問の単射性から入力が等しくなり、型変換の後も重複がないと分かります。

### Lean での証明

```lean
example : Function.Injective TextII.intRank := by
  intro a b hab
  have h := congrArg (Nat.cast : ℕ → ℤ) hab
  rw [TextII.intRankCast a, TextII.intRankCast b] at h
  exact TextII.intRankZInj h
```

</details>

## 第14問　偶数番号の原像

偶数番号 k を受け取ったとき、どの整数に戻るかを確かめます。`k / 2` は自然数の商です。負号を付ける前に整数へ移すのはなぜでしょうか。

```lean
example (k : ℕ) (hk : k % 2 = 0) : TextII.intRank (-((k / 2 : ℕ) : ℤ)) = k := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
商を q とすると、余りが 0 なので k は 2q です。整数 −q は 0 以下で、その番号は −2 × (−q) です。したがって元の k に戻ります。k が 0 の場合もこの計算に含まれます。

### Lean での証明

```lean
example (k : ℕ) (hk : k % 2 = 0) : TextII.intRank (-((k / 2 : ℕ) : ℤ)) = k := by
  have hz : ¬ 0 < -((k / 2 : ℕ) : ℤ) := by omega
  have h := TextII.intRankCast (-((k / 2 : ℕ) : ℤ))
  rw [TextII.intRankZ, ite_eq_right hz] at h
  omega
```

</details>

## 第15問　奇数番号の原像

第14問と違って、今度の番号には 2 で割ると余りがあります。商に 1 を足した正の整数を番号の式へ戻してみましょう。

```lean
example (k : ℕ) (hk : k % 2 ≠ 0) : TextII.intRank (((k / 2 : ℕ) : ℤ) + 1) = k := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
商を q とすると k は 2q + 1 です。q + 1 は正なので、番号は 2(q + 1) − 1 となり、ちょうど k に一致します。

### Lean での証明

```lean
example (k : ℕ) (hk : k % 2 ≠ 0) : TextII.intRank (((k / 2 : ℕ) : ℤ) + 1) = k := by
  have hz : 0 < ((k / 2 : ℕ) : ℤ) + 1 := by omega
  have h := TextII.intRankCast (((k / 2 : ℕ) : ℤ) + 1)
  rw [TextII.intRankZ, ite_eq_left hz] at h
  omega
```

</details>

## 第16問　整数の番号付けは全射

第14・15問の計算を、番号から入力を探す一つの手順にまとめます。与えられた k の何を調べれば、使う等式を決められますか。

```lean
example : Function.Surjective TextII.intRank := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2 で割った余りが 0 なら第14問、それ以外なら第15問で原像を与えられます。どの自然数にも対応する整数があるので全射です。

### Lean での証明

```lean
example : Function.Surjective TextII.intRank := by
  intro k
  by_cases hk : k % 2 = 0
  exact ⟨-((k / 2 : ℕ) : ℤ), TextII.intRankEven k hk⟩
  exact ⟨((k / 2 : ℕ) : ℤ) + 1, TextII.intRankOdd k hk⟩
```

</details>

## 第17問　整数は可算無限

第13問と第16問をまとめた `TextII.intEquiv` は整数から自然数への全単射です。第5問の定義が要求する向きに合わせるにはどうしますか。

```lean
example : TextII.CountablyInfinite ℤ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第13問で番号の重複がなく、第16問で余る番号がないことが分かりました。この全単射の向きを逆にすると、自然数と整数の一対一の対応が得られます。Lean の `TextII.intEquiv` は `Equiv.ofBijective` を使いますが、逆の式は奇偶別にも書けます。

### Lean での証明

```lean
example : TextII.CountablyInfinite ℤ := by
  exact ⟨TextII.intEquiv.symm⟩
```

</details>

### 紙で考える課題

−3 から 3 までの各整数について、今回の `TextII.intRank` と第18回第47問の `TextII.intCode` の値を表にしてください。今回の番号を整数に戻す式を奇数・偶数に分けて書き、二つの番号付けがどう違うか説明しましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

0 の左右を交互にたどると、どちらの列にもすべての整数が一度ずつ現れます。0 に付ける番号に注目しましょう。

| 整数 z | 第19回の `intRank` | 第18回の `intCode` |
|---:|---:|---:|
| −3 | 6 | 6 |
| −2 | 4 | 4 |
| −1 | 2 | 2 |
| 0 | 0 | 1 |
| 1 | 1 | 3 |
| 2 | 3 | 5 |
| 3 | 5 | 7 |

第19回は 0 から始まります。偶数番号 `2k` を `−k` に、奇数番号 `2k + 1` を `k + 1` に戻します。実際、`−k` の番号は `−2(−k) = 2k` で、`k + 1` の番号は `2(k + 1) − 1 = 2k + 1` です。逆に、任意の非正整数は `−k`、任意の正整数は `k + 1` と一意に書けるので、整数から出発しても元に戻ります。

第18回は正の自然数を使うため、最初の番号は 1 です。負の整数の番号は同じですが、0 は 1 に移り、正の整数の番号はそれぞれ 2 増えます。

</details>

## 第18問　三角数の計算

自然数の組を、成分の和が小さい順に並べたいと思います。長さが 1、2、3、4 の列を順に置くと、次の列は何番から始まるでしょうか。最初の番号は 0 です。

```lean
example : TextII.tri 4 = 10 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
三角数 `TextII.tri n` は 1 から n までの和で、初期値は 0 です。4 列の点の総数は 10 なので、0 から 9 までを使い、次は 10 番から始まります。

### Lean での証明

```lean
example : TextII.tri 4 = 10 := by
  rfl
```

</details>

## 第19問　三角数の公式：帰納段階

三角数の公式を 2 倍した形で考えます。n までの和に次の項を足したとき、帰納法の仮定を使える部分はどこに現れますか。

```lean
example (n : ℕ) (ih : 2 * TextII.tri n = n * (n + 1)) : 2 * TextII.tri (n + 1) = (n + 1) * (n + 1 + 1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`T(n + 1) = T(n) + (n + 1)` を 2 倍して分配します。`2T(n)` を `n(n + 1)` に替えると、全体は `(n + 1)(n + 2)` になります。

### Lean での証明

```lean
example (n : ℕ) (ih : 2 * TextII.tri n = n * (n + 1)) : 2 * TextII.tri (n + 1) = (n + 1) * (n + 1 + 1) := by
  rw [TextII.tri]
  have h : 2 * (TextII.tri n + (n + 1)) = 2 * TextII.tri n + 2 * (n + 1) := by ring
  rw [h, ih]
  ring
```

</details>

## 第20問　三角数の公式：帰納法

第19問の計算だけで、すべての自然数について公式を主張できるでしょうか。`revert n` で n をゴールに戻し、出発点も確かめます。

```lean
example (n : ℕ) : 2 * TextII.tri n = n * (n + 1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
n が 0 のとき両辺は 0 です。n で公式が成り立つと仮定すれば、第19問により n + 1 でも成り立ちます。数学的帰納法により、すべての n で `2T(n) = n(n + 1)` が成立します。

### Lean での証明

```lean
example (n : ℕ) : 2 * TextII.tri n = n * (n + 1) := by
  revert n
  apply TextII.natInduction
  rfl
  exact TextII.triTwiceStep
```

</details>

## 第21問　三角数の単調性

三角数を対角線の開始番号に使うには、後ろの対角線が前に戻らないことが大切です。隣り合う段階を比較するだけで、任意の二段階を比較できるでしょうか。

```lean
example : Monotone TextII.tri := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
隣に進むと n + 1 を加えるので値は減りません。この比較を繰り返せば、`m ≤ n` のとき `T(m) ≤ T(n)` が従います。これが `Monotone` の意味です。

### Lean での証明

```lean
example : Monotone TextII.tri := by
  apply monotone_nat_of_le_succ
  intro n
  change TextII.tri n ≤ TextII.tri n + (n + 1)
  omega
```

</details>

## 第22問　対角線による番号付けの例

組 (a, b) を成分の和 s が等しい対角線に集め、第一成分が小さい順に読みます。開始番号 `T(s)` から何個進めば (1, 2) に着きますか。

```lean
example : TextII.diagCode (1, 2) = 7 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
和が 3 の対角線は `T(3) = 6` から始まります。先頭 (0, 3) の次が (1, 2) なので、番号は 7 です。一般に `TextII.diagCode (a, b) = TextII.tri (a + b) + a` となります。

### Lean での証明

```lean
example : TextII.diagCode (1, 2) = 7 := by
  rfl
```

</details>

## 第23問　異なる対角線の番号は重ならない

一つの対角線で最も遅い点と、次の対角線の先頭を比べます。成分の和が s なら、第一成分は最大でいくつになりますか。

```lean
example (a b c d : ℕ) (h : a + b < c + d) : TextII.diagCode (a, b) < TextII.diagCode (c, d) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
和が s の対角線の末尾は `T(s) + s`、次の先頭は `T(s) + s + 1` です。それより後の対角線の先頭は第21問によりさらに小さくはならないので、番号は重なりません。

### Lean での証明

```lean
example (a b c d : ℕ) (h : a + b < c + d) : TextII.diagCode (a, b) < TextII.diagCode (c, d) := by
  have ht : TextII.tri (a + b + 1) ≤ TextII.tri (c + d) := TextII.triMono (by omega)
  rw [TextII.tri] at ht
  simp only [TextII.diagCode]
  omega
```

</details>

## 第24問　等しい番号なら同じ対角線

番号が一致した二つの組が、違う対角線にあると仮定してみましょう。どちらが先に来ても第23問と両立するでしょうか。

```lean
example (a b c d : ℕ) (h : TextII.diagCode (a, b) = TextII.diagCode (c, d)) : a + b = c + d := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
和が異なれば、どちらか一方が小さくなります。どちらの順でも第23問により番号に大小が生じ、仮定に矛盾します。`by_contra` の背理法と `by_cases` の場合分けで排中律を使いました。自然数の等号と大小は判定可能なので、ここでの排中律はそれぞれの判定からも得られます。

### Lean での証明

```lean
example (a b c d : ℕ) (h : TextII.diagCode (a, b) = TextII.diagCode (c, d)) : a + b = c + d := by
  by_contra hn
  by_cases hl : a + b < c + d
  have ht := TextII.diagSeparated a b c d hl
  omega
  have hg : c + d < a + b := by omega
  have ht := TextII.diagSeparated c d a b hg
  omega
```

</details>

## 第25問　対角線の番号付けは単射

第24問で対角線が決まったら、番号のどの部分から第一成分を読み取れるでしょうか。二つの成分を順に復元します。

```lean
example : Function.Injective TextII.diagCode := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
開始番号が共通なので、それを両辺から消すと第一成分が一致します。成分の和も等しいので第二成分も一致し、二つの組は同じです。

### Lean での証明

```lean
example : Function.Injective TextII.diagCode := by
  intro p q h
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  have hs := TextII.diagSame a b c d h
  simp only [TextII.diagCode] at h
  rw [hs] at h
  have ha : a = c := by omega
  have hb : b = d := by omega
  rw [ha, hb]
```

</details>

## 第26問　全射性：次の対角線へ

第二成分が 0 になると、その対角線は終わります。末尾 (a, 0) の次に新しい対角線の先頭 (0, a + 1) を置くと、番号はちょうど 1 増えるでしょうか。

```lean
example (a k : ℕ) (h : TextII.diagCode (a, 0) = k) : TextII.diagCode (0, a + 1) = k + 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
末尾は `T(a) + a`、次の先頭は `T(a + 1)` です。三角数の再帰式を一度使うと差が 1 だと分かります。`at h ⊢` で仮定 h とゴールを同時に整理しました。

### Lean での証明

```lean
example (a k : ℕ) (h : TextII.diagCode (a, 0) = k) : TextII.diagCode (0, a + 1) = k + 1 := by
  simp only [TextII.diagCode, Nat.add_zero, Nat.zero_add] at h ⊢
  rw [TextII.tri]
  omega
```

</details>

## 第27問　全射性：同じ対角線を進む

第26問と違って、まだ同じ対角線を進めます。組 (a, b + 1) から (a + 1, b) へ移るとき、番号の式のうち変わらない部分はどこでしょうか。

```lean
example (a b k : ℕ) (h : TextII.diagCode (a, b + 1) = k) : TextII.diagCode (a + 1, b) = k + 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
成分の和が等しいため三角数の項は共通です。先頭からの位置を表す第一成分だけが 1 増えるので、番号も 1 増えます。

### Lean での証明

```lean
example (a b k : ℕ) (h : TextII.diagCode (a, b + 1) = k) : TextII.diagCode (a + 1, b) = k + 1 := by
  simp only [TextII.diagCode] at h ⊢
  have hs : a + 1 + b = a + (b + 1) := by omega
  rw [hs]
  omega
```

</details>

## 第28問　全射性：帰納段階

番号 k を持つ組が一つ見つかったとします。第26・27問のどちらで次の組を作るかは、その組のどちらの成分で決まりますか。

```lean
example (k : ℕ) (ih : ∃ p : ℕ × ℕ, TextII.diagCode p = k) : ∃ p : ℕ × ℕ, TextII.diagCode p = k + 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第二成分が 0 なら次の対角線へ、後続の形なら同じ対角線の次の点へ進みます。どちらでも k + 1 を持つ組が存在するので、帰納段階が完成します。

### Lean での証明

```lean
example (k : ℕ) (ih : ∃ p : ℕ × ℕ, TextII.diagCode p = k) : ∃ p : ℕ × ℕ, TextII.diagCode p = k + 1 := by
  rcases ih with ⟨⟨a, b⟩, h⟩
  rcases b with _ | b
  exact ⟨(0, a + 1), TextII.diagNextRow a k h⟩
  exact ⟨(a + 1, b), TextII.diagNextWithin a b k h⟩
```

</details>

## 第29問　対角線の番号付けは全射

第28問で番号を一つずつ増やせると分かりました。全射性を示すために、最初の番号を持つ組を自分で探してみましょう。

```lean
example : Function.Surjective TextII.diagCode := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
組 (0, 0) は番号 0 を持ちます。第28問で任意の k から k + 1 へ進めるので、帰納法によりすべての自然数に原像があります。

### Lean での証明

```lean
example : Function.Surjective TextII.diagCode := by
  unfold Function.Surjective
  apply TextII.natInduction
  exact ⟨(0, 0), rfl⟩
  exact TextII.diagSurjStep
```

</details>

## 第30問　自然数の組は可算無限

第25問と第29問から得た `TextII.diagEquiv` で、自然数の組を一本の列にできますか。第17問と同じように、対応の向きを確かめます。

```lean
example : TextII.CountablyInfinite (ℕ × ℕ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各対角線に入る前に使った番号を三角数で数え、そこに第一成分を足します。第25問で単射性、第29問で全射性が分かったので、逆向きに読むとすべての組が一度ずつ現れます。Lean では `Equiv.ofBijective` から逆向きの対応を得ています。

### Lean での証明

```lean
example : TextII.CountablyInfinite (ℕ × ℕ) := by
  exact ⟨TextII.diagEquiv.symm⟩
```

</details>

### 紙で考える課題

番号 0 から 14 までの組 (a, b) を対角線ごとに書き出してください。次に、三角数から番号 20 の組を逆算しましょう。途中の番号を全部書かずに求められますか。

<details>
<summary>紙の課題の解答例を開く</summary>

成分の和を `s = a + b` とします。一つ前の対角線までに `T(s) = s(s + 1)/2` 個の組があるので、この対角線では `T(s)` から番号を振ります。第一成分 a が 1 増えるたびに、第二成分 b は 1 減ります。

![横軸は第一成分 a、縦軸は第二成分 b。左上から右下に向かう同じ色の線上で番号が一つずつ増えます。](world19-diagonals.svg)

| 和 s | 番号 | 組 (a, b) |
|---:|---:|:---|
| 0 | 0 | (0, 0) |
| 1 | 1 | (0, 1) |
| 1 | 2 | (1, 0) |
| 2 | 3 | (0, 2) |
| 2 | 4 | (1, 1) |
| 2 | 5 | (2, 0) |
| 3 | 6 | (0, 3) |
| 3 | 7 | (1, 2) |
| 3 | 8 | (2, 1) |
| 3 | 9 | (3, 0) |
| 4 | 10 | (0, 4) |
| 4 | 11 | (1, 3) |
| 4 | 12 | (2, 2) |
| 4 | 13 | (3, 1) |
| 4 | 14 | (4, 0) |

番号 20 では `T(5) = 15 ≤ 20 < 21 = T(6)` なので、和は 5 です。対角線の先頭から `20 − 15 = 5` 個進むと、`a = 5`、`b = 5 − 5 = 0` です。したがって答えは **(5, 0)** です。検算すると `T(5 + 0) + 5 = 20` で、次の番号 21 は新しい対角線の先頭 (0, 6) に移ります。

</details>

## 第31問　最初の番号に対応する値

同じ値が何度も現れる列挙 `e : ℕ → α` から、各値に一つだけ番号を付けたいとします。`TextII.firstIndex e he a` は a が初めて現れる位置です。その位置を e に入れると何が返りますか。

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) : e (TextII.firstIndex e he a) = a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
全射性 `he` から、`e n = a` となる n が存在します。`Nat.find_spec` は最小の番号も条件を満たすことを保証します。任意の型 α では等号の判定法が与えられていないので、ここでは `Nat.find` に必要な判定を古典論理で補っています。

### Lean での証明

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) : e (TextII.firstIndex e he a) = a := by
  classical
  unfold TextII.firstIndex
  exact Nat.find_spec (he a)
```

</details>

## 第32問　最初の番号の最小性

第31問の値の復元だけでは、選んだ番号が最初だとは言えません。別の出現位置 n が与えられたら、どんな不等式を示す必要がありますか。

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) (n : ℕ) (hn : e n = a) : TextII.firstIndex e he a ≤ n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`hn : e n = a` は n も候補の一つであることを示します。`Nat.find_min'` にこれを渡すと、最初の番号は n 以下です。第31問と同じく判定に古典論理を使います。最小の自然数という規則で番号が一意に決まります。

### Lean での証明

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) (n : ℕ) (hn : e n = a) : TextII.firstIndex e he a ≤ n := by
  classical
  unfold TextII.firstIndex
  exact Nat.find_min' (he a) hn
```

</details>

## 第33問　最初の番号を取る写像は単射

二つの値が同じ位置に初めて現れたとします。その位置の値を読み直せば、第31問と第32問のどちらを使って二つの値が等しいと分かりますか。

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Function.Injective (TextII.firstIndex e he) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
番号の等号の両辺に e を作用させ、第31問で元の値に戻します。最小性を使わずに単射性が従いました。各値に決まった出現位置を一つずつ対応させれば、同じ議論ができます。

### Lean での証明

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Function.Injective (TextII.firstIndex e he) := by
  intro a b hab
  have h := congrArg e hab
  rw [TextII.firstIndexSpec e he a, TextII.firstIndexSpec e he b] at h
  exact h
```

</details>

## 第34問　全射による列挙から可算性

第33問の単射は、どの型からどの型へ向かっていますか。列挙に重複がある場合にも第1問の可算性を得られるか確かめます。

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Countable α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
最初の位置を取ると α から ℕ への単射が得られます。ℕ は可算なので `Function.Injective.countable` が使えます。もとの列挙が単射である必要はありません。

### Lean での証明

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Countable α := by
  exact Function.Injective.countable (TextII.firstIndexInj e he)
```

</details>

## 第35問　可算集合の像は可算

定義域が可算でも、写像 f が終域のすべての元に届くとは限りません。第13回で学んだ終域の取り替えを使うと、どこへの全射が作れますか。

```lean
example {α β : Type*} [Countable α] (f : α → β) : (Set.range f).Countable := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
終域を `Set.range f` に限ると、そのどの元にも定義域の元が対応します。よって `TextII.toRangeSurjective f` が与える全射と定義域の可算性から、像は可算です。元の終域の大きさは問いません。

### Lean での証明

```lean
example {α β : Type*} [Countable α] (f : α → β) : (Set.range f).Countable := by
  exact Function.Surjective.countable (TextII.toRangeSurjective f)
```

</details>

## 第36問　非空集合の可算性と列挙

第34問の逆向きにも進めるでしょうか。可算な型から列挙を作るとき、番号が余った位置にも何か値を入れなければなりません。ここで `[Nonempty α]` を仮定します。

```lean
example (α : Type*) [Nonempty α] : Countable α ↔ ∃ e : ℕ → α, Function.Surjective e := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
可算なら単射で各元に番号を付け、余った番号には決めておいた一つの元を入れます。これで全射ができます。逆向きは第34問です。非空性を使うのは番号の空きを埋めるときです。

### Lean での証明

```lean
example (α : Type*) [Nonempty α] : Countable α ↔ ∃ e : ℕ → α, Function.Surjective e := by
  constructor
  intro hc
  letI : Countable α := hc
  exact exists_surjective_nat α
  intro h
  rcases h with ⟨e, he⟩
  exact TextII.countableFromEnumeration e he
```

</details>

## 第37問　空集合には自然数からの写像がない

第36問から非空性を外せない理由を `Fin 0` で調べます。空の型にも番号は付けられますが、自然数を入力とする写像の出力はどこから取れるでしょうか。

```lean
example : ¬ Nonempty (ℕ → Fin 0) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`e : ℕ → Fin 0` があると、どの自然数を入れても空の型の元ができてしまいます。`Fin.elim0` で矛盾が得られます。空の型からの単射と、空の型への列挙の違いがここにあります。

### Lean での証明

```lean
example : ¬ Nonempty (ℕ → Fin 0) := by
  intro h
  rcases h with ⟨e⟩
  exact Fin.elim0 (e 0)
```

</details>

## 第38問　正の自然数を正の有理数に変換する

正の分数を作る前に、自然数としての正性を有理数の不等式に移します。`exact_mod_cast h` は型変換を整理してから証明 h を使います。`n.property` はどの型での正性でしょうか。

```lean
example (n : TextII.PosNat) : (0 : ℚ) < (n.val : ℚ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`n.property` は自然数での `0 < n.val` です。有理数に移しても正性は保たれます。画面の `↑↑n` は、正の自然数から自然数の値を取り出し、さらに有理数に移したものです。

### Lean での証明

```lean
example (n : TextII.PosNat) : (0 : ℚ) < (n.val : ℚ) := by
  exact_mod_cast n.property
```

</details>

## 第39問　正の有理数の分子は正

正の有理数 r を既約分数で書いたとき、分子の符号を分母からどう判断できますか。`r.val.num` は整数、`r.val.den` は正の自然数です。

```lean
example (r : TextII.PosRat) : 0 < r.val.num := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
分子が正でないと仮定すると、正の分母で割った値は 0 以下です。`Rat.num_div_den` によりその値は r 自身なので、r の正性と矛盾します。`by_contra` で背理法を使いました。分子の符号は整数の比較で判定できます。

### Lean での証明

```lean
example (r : TextII.PosRat) : 0 < r.val.num := by
  have hd : (0 : ℚ) < (r.val.den : ℚ) := by exact_mod_cast r.val.den_pos
  by_contra hn
  have hnq : (r.val.num : ℚ) ≤ 0 := by exact_mod_cast (le_of_not_gt hn)
  have hbad : (r.val.num : ℚ) / (r.val.den : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnq (le_of_lt hd)
  rw [Rat.num_div_den] at hbad
  exact (not_le_of_gt r.property) hbad
```

</details>

## 第40問　正の有理数への分数写像は全射

第39問の分子を正の自然数に直し、分母と組にします。二つの正の自然数から分数を作る `TextII.posFraction` で、もとの有理数を復元できるでしょうか。

```lean
example : Function.Surjective TextII.posFraction := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
分子が正なので `Int.toNat` による変換で値は変わりません。分母はもとから正です。二つの値を有理数に移して割ると、`Rat.num_div_den` によって元の値が得られます。したがって全射です。

### Lean での証明

```lean
example : Function.Surjective TextII.posFraction := by
  intro r
  have hn := TextII.posRatNumPos r
  have hp : 0 < r.val.num.toNat := by omega
  refine ⟨(⟨r.val.num.toNat, hp⟩, ⟨r.val.den, r.val.den_pos⟩), ?_⟩
  apply Subtype.ext
  change (r.val.num.toNat : ℚ) / (r.val.den : ℚ) = r.val
  have hc : (r.val.num.toNat : ℤ) = r.val.num := Int.toNat_of_nonneg (le_of_lt hn)
  have hcq : (r.val.num.toNat : ℚ) = (r.val.num : ℚ) := by exact_mod_cast hc
  rw [hcq]
  exact Rat.num_div_den r.val
```

</details>

## 第41問　正の有理数は可算

1/2 と 2/4 は同じ有理数です。分数の表し方に重複があっても、第40問の結果だけで正の有理数を数えられるでしょうか。

```lean
example : Countable TextII.PosRat := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の自然数の組は可算です。そこから正の有理数への全射があるので、`Function.Surjective.countable` によって正の有理数も可算です。

### Lean での証明

```lean
example : Countable TextII.PosRat := by
  exact Function.Surjective.countable TextII.posFractionSurj
```

</details>

## 第42問　符号付き分数写像は全射

0 や負の数にも届くように分数の写像を広げます。第40問で必要だった分子の型変換を、どのように省けますか。

```lean
example : Function.Surjective TextII.fraction := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
分子を整数にしておけば、任意の有理数 r に対し `r.num` がそのまま使えます。`r.den_pos` で分母に正性を添えると、`Rat.num_div_den r` が原像の条件を示します。

### Lean での証明

```lean
example : Function.Surjective TextII.fraction := by
  intro r
  refine ⟨(r.num, ⟨r.den, r.den_pos⟩), ?_⟩
  exact Rat.num_div_den r
```

</details>

## 第43問　有理数全体は可算

第42問では分子と分母の型が異なります。整数と正の自然数の組を数えられることから、どの型の可算性が従いますか。

```lean
example : Countable ℚ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
整数も正の自然数も可算なので、その直積は可算です。`TextII.fractionSurj` が有理数全体への全射を与えるため、有理数は可算です。負の有理数も 0 も含みます。

### Lean での証明

```lean
example : Countable ℚ := by
  exact Function.Surjective.countable TextII.fractionSurj
```

</details>

## 第44問　自然数から有理数への単射

第43問の「可算」だけでは有限の可能性が残ります。自然数を分母 1 の有理数に移すと、別の二つの自然数が同じ値になることはありますか。

```lean
example : Function.Injective (fun n : ℕ => (n : ℚ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自然数を有理数に移した後の等号は `exact_mod_cast` で自然数の等号に戻せます。したがってこの写像は単射で、有理数は少なくとも自然数と同じだけあります。

### Lean での証明

```lean
example : Function.Injective (fun n : ℕ => (n : ℚ)) := by
  intro a b h
  change (a : ℚ) = (b : ℚ) at h
  exact_mod_cast h
```

</details>

## 第45問　有理数は可算無限

第43問は有理数に番号を付け、第44問は自然数を有理数に埋め込みました。第6問で使った定理に、この二つをどちらの順で渡しますか。

```lean
example : TextII.CountablyInfinite ℚ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
可算性から有理数を自然数へ送る単射が得られます。逆向きには第44問の単射があります。Schröder–Bernstein の定理で自然数から有理数への全単射を得て、`Equiv.ofBijective` で逆写像を備えた対応にします。この構成では古典的選択を使います。

### Lean での証明

```lean
example : TextII.CountablyInfinite ℚ := by
  letI : Countable ℚ := TextII.rationalsCountable
  rcases Countable.exists_injective_nat ℚ with ⟨f, hf⟩
  rcases TextII.schroederBernstein (Nat.cast : ℕ → ℚ) f TextII.natRatInj hf with ⟨g, hg⟩
  exact ⟨Equiv.ofBijective g hg⟩
```

</details>

## 第46問　有理数の稠密性

有理数には自然数の番号が付くのに、大小の順に見たとき「すぐ次」の有理数はあるでしょうか。任意の二つの異なる有理数の間に、もう一つ見つけてください。

```lean
example (a b : ℚ) (h : a < b) : ∃ c : ℚ, a < c ∧ c < b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
a < b のとき、例えば和を 2 で割った数を選ぶと、両端からの距離はともに (b − a)/2 で正です。中点のほかに、a から b に向かって 1/3 だけ進んだ有理数も両者の間にあります。可算性は番号の存在、ここでの稠密性は大小の間に別の元があることです。

### Lean での証明

```lean
example (a b : ℚ) (h : a < b) : ∃ c : ℚ, a < c ∧ c < b := by
  refine ⟨(a + b) / 2, ?_, ?_⟩
  linarith
  linarith
```

</details>

## 第47問　可算個の可算集合の和

行の集合も、どの行の中身も可算だとします。空の行や同じ元が複数の行に現れる場合も含め、表の全体を一つの自然数で番号付けできるでしょうか。

```lean
example {α ι : Type*} [Countable ι] (A : ι → Set α) (hA : ∀ i, (A i).Countable) : (⋃ i, A i).Countable := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
可算な添字に重複のない番号を付け、各行からも自然数への単射を一つずつ選びます。ここで各行に単射が存在するという情報から一斉に番号付けをそろえるのが、可算選択を使う箇所です。行番号と行内の番号を第25問の方法で一つの番号にします。同じ元が複数の行にあるときは最小の番号を採ればよく、異なる元は同じ番号になりません。空の行に番号を付ける対象はありません。Lean では `Set.countable_iUnion` にこの議論を任せます。

### Lean での証明

```lean
example {α ι : Type*} [Countable ι] (A : ι → Set α) (hA : ∀ i, (A i).Countable) : (⋃ i, A i).Countable := by
  exact Set.countable_iUnion hA
```

</details>

## 第48問　依存する直積から和集合への全射

行番号 n によって置ける値が変わる表を、`Σ n : ℕ, ↥(A n)` と書きます。行の情報を忘れて和集合の元だけを残すと、どこかの元が漏れるでしょうか。

```lean
example {α : Type*} (A : ℕ → Set α) : Function.Surjective (TextII.unionMap A) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
和集合の一つの元 x を固定すれば、所属条件から x が現れる行 n を取り出せます。n とその行の元を組にして渡せば、値は x のままです。全射性には各 x について原像の存在を示せば十分です。

### Lean での証明

```lean
example {α : Type*} (A : ℕ → Set α) : Function.Surjective (TextII.unionMap A) := by
  intro x
  rcases Set.mem_iUnion.mp x.property with ⟨n, hn⟩
  refine ⟨⟨n, ⟨x.val, hn⟩⟩, ?_⟩
  apply Subtype.ext
  rfl
```

</details>

## 第49問　三元集合との直積の単射

各行がちょうど 3 個の欄を持つ表を考えます。行番号 a と列番号 r を `3 * a + r.val` にまとめると、番号の重複を防ぐのに `Fin 3` のどの条件が効くでしょうか。

```lean
example : Function.Injective TextII.block3 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
列番号は 0 以上 3 未満です。二つの番号が等しいとき、3 で割った商が行番号、余りが列番号になるので、それぞれが一致します。列の値の等号を `Fin.ext` で元の等号に戻せば、組も一致します。

### Lean での証明

```lean
example : Function.Injective TextII.block3 := by
  intro p q h
  rcases p with ⟨a, r⟩
  rcases q with ⟨b, s⟩
  change 3 * a + r.val = 3 * b + s.val at h
  have hr : r.val < 3 := r.isLt
  have hs : s.val < 3 := s.isLt
  have hab : a = b := by omega
  have hrs : r.val = s.val := by omega
  have he : r = s := Fin.ext hrs
  subst b
  subst s
  rfl
```

</details>

## 第50問　三元集合との直積の全射

第49問の表では、どんな自然数もいずれかの欄に入るでしょうか。番号から行と列を逆算し、特に列が `Fin 3` に収まることを確かめます。

```lean
example : Function.Surjective TextII.block3 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
番号 m を 3 で割ると、商と 3 未満の余りが得られます。余りに範囲の証明を添えて列番号にします。商を 3 倍して余りを加えると m に戻るので、どの番号にも原像があります。

### Lean での証明

```lean
example : Function.Surjective TextII.block3 := by
  intro m
  have hm : m % 3 < 3 := by omega
  refine ⟨(m / 3, ⟨m % 3, hm⟩), ?_⟩
  change 3 * (m / 3) + m % 3 = m
  omega
```

</details>

## 第51問　ℕ × Fin 3 は可算無限

第49・50問から、1 行に 3 個ずつ並ぶ表をどんな順に読めますか。目標の全単射が表から番号へ向かうのか、番号から表へ向かうのかに注意しましょう。

```lean
example : TextII.CountablyInfinite (ℕ × Fin 3) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
`TextII.block3` は各欄に重複も欠番もなく番号を付けます。`Equiv.ofBijective` で全単射にまとめ、その逆向きを取ると、ℕ から ℕ × Fin 3 への対応が得られます。商と余りを使えばこの逆写像を直接書くこともできます。

### Lean での証明

```lean
example : TextII.CountablyInfinite (ℕ × Fin 3) := by
  exact ⟨(Equiv.ofBijective TextII.block3 ⟨TextII.block3Inj, TextII.block3Surj⟩).symm⟩
```

</details>

## 第52問　分母固定の集合は可算

今度は表の行を正の分母 q で指定します。分子を整数全体で動かしてできる行を、どの写像の値域と見れば第35問を使えるでしょうか。

```lean
example (q : TextII.PosNat) : (TextII.denominatorRow q).Countable := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
分母を q に固定すると、行の集合は整数 p に分数 p/q を対応させる写像の像です。整数は可算なので、その像も可算です。規約として、ここでは約分前の表示も許します。

### Lean での証明

```lean
example (q : TextII.PosNat) : (TextII.denominatorRow q).Countable := by
  unfold TextII.denominatorRow
  apply TextII.countableRange
```

</details>

## 第53問　すべての分母の和集合

第52問の行を全部合わせます。どの有理数にも少なくとも一つ所属する行があるでしょうか。同じ数が複数の行に載ってもよいことに注意します。

```lean
example : (⋃ q : TextII.PosNat, TextII.denominatorRow q) = Set.univ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
どの行の値も有理数です。逆に有理数 r を取ると、その正の分母 `r.den` の行で分子を `r.num` とすれば r が現れます。両方向の所属が成り立つので、和集合は `Set.univ` に等しくなります。

### Lean での証明

```lean
example : (⋃ q : TextII.PosNat, TextII.denominatorRow q) = Set.univ := by
  ext r
  constructor
  intro hr
  exact Set.mem_univ r
  intro hr
  apply Set.mem_iUnion.mpr
  exact ⟨⟨r.den, r.den_pos⟩, ⟨r.num, Rat.num_div_den r⟩⟩
```

</details>

## 第54問　可算和による有理数の可算性

第43問では分子と分母の組をまとめて使いました。今回は第52問で数えた各行と第53問の等式を使って、有理数全体の可算性をどう導けますか。

```lean
example : Countable ℚ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
正の分母は可算個で、各行は第52問により可算です。第47問の可算和の定理によって和集合が可算になり、第53問の等式で有理数全体に戻せます。この証明は第47問を経由するため、行ごとの番号付けを一斉に選ぶ可算選択の議論を含みます。

### Lean での証明

```lean
example : Countable ℚ := by
  have h := TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable
  rw [TextII.denominatorUnion] at h
  exact Set.countable_univ_iff.mp h
```

</details>

## 第55問　共通列挙規則の全射性

第54問の各行で分母だけを替え、分子には同じ整数の列を使ってみます。任意の有理数 r が現れる行と、その行での位置を一緒に指定できますか。

```lean
example : Function.Surjective (fun p : TextII.PosNat × ℕ => TextII.commonEnumeration p.1 p.2) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
行には r の正の分母を、位置には `TextII.intEquiv r.num` を使います。`TextII.intEquiv.symm` で分子を取り戻し、分母で割ると r になります。どの分母でも同じ計算が使えるので、共通規則による写像は全射です。

### Lean での証明

```lean
example : Function.Surjective (fun p : TextII.PosNat × ℕ => TextII.commonEnumeration p.1 p.2) := by
  intro r
  refine ⟨(⟨r.den, r.den_pos⟩, TextII.intEquiv r.num), ?_⟩
  simp only [TextII.commonEnumeration]
  rw [TextII.intEquiv.symm_apply_apply]
  exact Rat.num_div_den r
```

</details>

## 第56問　総仕上げ：共通列挙規則から可算性

第54問では一般の可算和の定理に頼りました。第55問のようにすべての分母に共通の列挙規則があれば、各行の番号付けを一斉に選ぶ手順を省けるでしょうか。

```lean
example : Countable ℚ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の分母と自然数の組は可算で、第55問によりその組から有理数全体への全射があります。一つの式がすべての行を扱うので、第47・54問で使った行ごとの可算選択を省けます。ただし今回の Lean 実装は `TextII.intEquiv` の逆写像を `Equiv.ofBijective` で作るため、`Classical.choice` に依存します。第14・15問の式で分子を直接復元することもできます。

### Lean での証明

```lean
example : Countable ℚ := by
  exact Function.Surjective.countable TextII.commonEnumerationSurj
```

### 第19回のまとめ

#### 番号を付ける向きと読み出す向き
異なる元に異なる自然数を割り当てる単射があれば、有限の場合も含めて可算です。非空なら、逆向きに重複を許す列挙を作ることもできます。列挙からは最初に現れる位置を取ると、重複のない番号に戻せます。空の型には自然数を入力する写像がありません。

#### 対角線で二つの番号を一つにする
成分の和が s の対角線は三角数 `T(s)` から始まります。第一成分の分だけ先へ進むと、組ごとに異なる番号が得られます。対角線の途中でも末尾でも次の番号に進めるので、すべての自然数を使い切ります。

#### 有理数の稠密性と可算性
分子と正の分母の組から、すべての有理数に届きます。逆に自然数を有理数の中へ埋め込めるので、有理数は可算無限です。大小の順では二点の間に必ず別の点がありますが、番号の順に並べるときは大小の順を保つ必要がありません。

#### 分母ごとに選ぶもの
第47・54問の可算和の議論では、各行に番号付けが存在することから、一斉に番号付けを選ぶところで可算選択を使います。第55・56問では、一つの整数の列をどの行にも使うことでこの選択を省きました。

#### 排中律と古典的選択
第24問では `by_contra` と `by_cases` で排中律を使います。ここで比べるのは自然数なので、等号と大小の判定からも排中律を得られます。一方、第31・32問の `Nat.find` には任意の型の等号を判定するために古典論理を使いました。第6・45・51問や第17・30問の対応では `Equiv.ofBijective` が古典的選択を使います。第56問も今回の整数の逆写像を通じて `Classical.choice` に依存します。これは行ごとの可算選択を省けるという数学上の工夫と区別してください。

第20回では、どんな列挙を作っても漏れが生じる例を調べます。

</details>

### 紙で考える課題

第47問の証明で、可算個の選択を一度に行うのはどこですか。第54問と第56問を比べ、有理数ではなぜその選択を省けるか説明してください。Lean の実装で使った逆写像と、紙で直接書ける逆の式も区別しましょう。

<details>
<summary>紙の課題の解答例を開く</summary>

**第47・54問で選ぶもの**

各集合 `Sᵢ` が可算なら、その元に重複なく番号を付ける単射 `cᵢ : Sᵢ → ℕ` が少なくとも一つ存在します。ここで、各 i について存在だけが分かっている単射を、全行にわたって一斉に一つずつ選ぶのが可算選択の出番です。行が空でも空写像が使えます。

こうして選んだ `cᵢ` と添字の番号を組にし、対角線の番号付けで一つの自然数にします。複数の行に同じ元が現れたら、得られる番号の最小値を使います。番号から行と行内の番号を復元でき、同じ行内では番号が重ならないので、異なる元が同じ最小値を持つことはありません。第54問は、分母 q ごとの集合にこの一般論を適用しました。

**第55・56問で一つの規則を使う方法**

正の分母 q が何であっても、第17問の課題で作った同じ逆の式を分子に使えます。`k ∈ ℕ` に対して

- `E(q, 2k) = (−k) / q`
- `E(q, 2k + 1) = (k + 1) / q`

と置きます。割り算は有理数で行います。任意の有理数 `p/q` は `E(q, intRank p)` に現れます。例えば `−2/3` は `E(3, 4)` にも `E(6, 8)` にも現れますが、全射なので重複は許されます。

この式は q と番号を受け取って値を決めるので、行ごとに列挙を選ぶ必要がありません。ここで省けたのはこの可算選択です。ゲームでは `TextII.intEquiv.symm` を `Equiv.ofBijective` から得ているため、Lean の証明には `Classical.choice` への依存が残ります。補助教材の `unrank` は偶奇から整数を直接計算します。

</details>
