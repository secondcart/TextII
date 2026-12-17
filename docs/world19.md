# 第19回　可算集合

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全56問。整数・自然数の組・有理数に番号を付けることが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World19Supplement.lean)

## 第1問　可算性の定義

「可算」は自然数へ単射があることです。有限の型もここに含みます。自然数と全単射がある場合だけを「可算無限」と呼びます。

可算は高々可算の意味です。Lean の自然数は0始まりです。

```lean
example (α : Type*) : Countable α ↔ ∃ f : α → ℕ, Function.Injective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
可算とは、各元に異なる自然数の番号を付けられることです。すべての番号を使い切る必要はないので、有限集合も含まれます。

### Lean での証明

```lean
example (α : Type*) : Countable α ↔ ∃ f : α → ℕ, Function.Injective f := by
  exact countable_iff_exists_injective α
```

</details>

## 第2問　有限型も可算である

「可算」は自然数へ単射があることです。有限の型もここに含みます。自然数と全単射がある場合だけを「可算無限」と呼びます。

自然数への単射を構成する目標に変えます。

```lean
example : Countable (Fin 3) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`Fin 3` の各元に、その値である 0、1、2 を割り当てれば重複しません。有限個しか番号を使わなくても可算性が成り立ちます。

### Lean での証明

```lean
example : Countable (Fin 3) := by
  apply (countable_iff_exists_injective (Fin 3)).mpr
  refine ⟨fun i : Fin 3 => i.val, ?_⟩
  intro a b hab
  apply Fin.ext
  exact hab
```

</details>

## 第3問　単射による可算性

「可算」は自然数へ単射があることです。有限の型もここに含みます。自然数と全単射がある場合だけを「可算無限」と呼びます。

自然数への単射の存在を示します。

```lean
example {α β : Type*} [Countable β] (f : α → β) (hf : Function.Injective f) : Countable α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
β が可算なら β から自然数への単射がある。その前に α から β への単射 f を合成する。合成も単射なので、α の各元にも重複しない自然数の番号が付く。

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

「可算」は自然数へ単射があることです。有限の型もここに含みます。自然数と全単射がある場合だけを「可算無限」と呼びます。

ここで示すのは `S.Countable` です。

```lean
example {α : Type*} [Countable α] (S : Set α) : S.Countable := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
全体で使っていた番号を部分集合の元だけに残しても、二つの元が同じ番号を持つことはありません。したがって部分集合も可算です。

### Lean での証明

```lean
example {α : Type*} [Countable α] (S : Set α) : S.Countable := by
  exact TextII.countableOfInj (TextII.inclusion S) (TextII.inclusionInjective S)
```

</details>

## 第5問　可算無限性の定義

「可算」は自然数へ単射があることです。有限の型もここに含みます。自然数と全単射がある場合だけを「可算無限」と呼びます。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。

```lean
example (α : Type*) : TextII.CountablyInfinite α ↔ Nonempty (ℕ ≃ α) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
可算無限とは自然数全体と全単射を持つことです。ここでは重複も欠番もない番号付けを求めます。

### Lean での証明

```lean
example (α : Type*) : TextII.CountablyInfinite α ↔ Nonempty (ℕ ≃ α) := by
  rfl
```

</details>

## 第6問　可算かつ無限なら可算無限

「可算」は自然数へ単射があることです。有限の型もここに含みます。自然数と全単射がある場合だけを「可算無限」と呼びます。

αから自然数への単射を得ます。

```lean
example (α : Type*) [Countable α] [Infinite α] : TextII.CountablyInfinite α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
可算性から自然数への単射があり、無限性から逆向きにも単射が取れます。両方向の比較がそろうので自然数と等濃です。

### Lean での証明

```lean
example (α : Type*) [Countable α] [Infinite α] : TextII.CountablyInfinite α := by
  rcases Countable.exists_injective_nat α with ⟨f, hf⟩
  rcases TextII.schroederBernstein (Infinite.natEmbedding α) f (Infinite.natEmbedding α).injective hf with ⟨g, hg⟩
  exact ⟨Equiv.ofBijective g hg⟩
```

</details>

## 第7問　可算無限なら可算

「可算」は自然数へ単射があることです。有限の型もここに含みます。自然数と全単射がある場合だけを「可算無限」と呼びます。

ここで示すのは `Countable α` です。

```lean
example (α : Type*) (h : TextII.CountablyInfinite α) : Countable α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自然数との全単射を逆向きに読むと、各元に自然数を割り当てる単射が得られます。これで可算性の条件が満たされます。

### Lean での証明

```lean
example (α : Type*) (h : TextII.CountablyInfinite α) : Countable α := by
  rcases h with ⟨e⟩
  exact Function.Injective.countable e.symm.injective
```

</details>

## 第8問　可算なら有限または可算無限

可算な型を有限な場合と無限な場合に分けます。無限な場合に自然数との全単射を作るには、可算性に加えてどちら向きの単射が必要でしょうか。

```lean
example (α : Type*) : Countable α ↔ Finite α ∨ TextII.CountablyInfinite α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
可算な型は有限であるか、無限である。無限なら自然数からその型への単射があり、可算性による逆向きの単射と合わせて全単射を得る。逆に有限な型も自然数と全単射を持つ型も可算である。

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

正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

式を整理して `0 ≤ if 0 < z then 2 * z - 1 else -2 * z` という形で考えてみましょう。

```lean
example (z : ℤ) : 0 ≤ TextII.intRankZ z := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の z には 2z − 1、それ以外には −2z を割り当てます。前者は 1 以上、後者は 0 以上なので負の番号は現れません。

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

正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

まず手で候補を挙げてから、有限個の計算で予想を確かめます。

```lean
example : TextII.intRank (-2) = 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
−2 は正でない側の規則を使うので、番号は −2 × (−2) = 4 です。負の整数には正の偶数番号が割り当てられます。

### Lean での証明

```lean
example : TextII.intRank (-2) = 4 := by
  decide
```

</details>

## 第11問　番号を整数に戻す

正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

式を整理して `↑(TextII.intRankZ z).toNat = TextII.intRankZ z` という形で考えてみましょう。

```lean
example (z : ℤ) : (TextII.intRank z : ℤ) = TextII.intRankZ z := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
もとの整数の番号は非負です。したがって自然数に変換してから整数に戻しても、元の番号の値がそのまま残ります。

### Lean での証明

```lean
example (z : ℤ) : (TextII.intRank z : ℤ) = TextII.intRankZ z := by
  unfold TextII.intRank
  exact Int.toNat_of_nonneg (TextII.intRankNonneg z)
```

</details>

## 第12問　整数の番号付けは単射

正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

二つの入力に対して出力が等しいと仮定します。出力のどの情報から元の入力を復元できるでしょうか。

```lean
example : Function.Injective TextII.intRankZ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の整数の番号は奇数、0 以下の整数の番号は偶数です。異なる枝の衝突はなく、同じ枝では一次式から元の整数が決まります。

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

正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

途中で `↑(TextII.intRank a) = ↑(TextII.intRank b)` が分かると、どの条件に使えるでしょうか。

```lean
example : Function.Injective TextII.intRank := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自然数としての番号が一致すれば、整数に戻した番号も一致します。整数値で確かめた単射性から元の整数が等しいと分かります。

### Lean での証明

```lean
example : Function.Injective TextII.intRank := by
  intro a b hab
  have h := congrArg (fun n : ℕ => (n : ℤ)) hab
  rw [TextII.intRankCast a, TextII.intRankCast b] at h
  exact TextII.intRankZInj h
```

</details>

## 第14問　偶数番号の原像

正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

途中で `¬0 < -↑(k / 2)` が分かると、どの条件に使えるでしょうか。

```lean
example (k : ℕ) (hk : k % 2 = 0) : TextII.intRank (-((k / 2 : ℕ) : ℤ)) = k := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
偶数番号 k = 2m には −m が対応します。k = 0 の場合も −m = 0 となり、同じ式で扱えます。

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

正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

途中で `0 < ↑(k / 2) + 1` が分かると、どの条件に使えるでしょうか。

```lean
example (k : ℕ) (hk : k % 2 ≠ 0) : TextII.intRank (((k / 2 : ℕ) : ℤ) + 1) = k := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
奇数番号 k = 2m + 1 には正の整数 m + 1 が対応します。実際に 2(m + 1) − 1 を計算すると k に戻ります。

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

正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

終域の元を先に固定します。それに写る入力を具体的にどう選ぶかがポイントです。

```lean
example : Function.Surjective TextII.intRank := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自然数の番号は偶数か奇数のどちらかです。それぞれの枝で原像を構成できたので、どの番号にも対応する整数が存在します。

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

正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

ここで示すのは `TextII.CountablyInfinite ℤ` です。

```lean
example : TextII.CountablyInfinite ℤ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
0 以下の整数を偶数番、正の整数を奇数番に対応させた。番号から符号と絶対値を復元でき、どの番号も使われる。この全単射を逆にすれば、自然数から整数への全単射となる。

### Lean での証明

```lean
example : TextII.CountablyInfinite ℤ := by
  exact ⟨TextII.intEquiv.symm⟩
```

</details>

## 第18問　三角数の計算

三角数 T(n) は 0 から n までの和です。T(n+1) = T(n) + (n+1) という再帰式を使い、次の対角線の開始位置を調べます。

等号の両辺を定義どおりに計算して、どの段階で同じ式になるか確認しましょう。

```lean
example : TextII.tri 4 = 10 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第 4 三角数は 1 + 2 + 3 + 4 = 10 です。格子点を対角線ごとに並べるとき、三角数はそれまでに使った番号の個数を表します。

### Lean での証明

```lean
example : TextII.tri 4 = 10 := by
  rfl
```

</details>

## 第19問　三角数の公式：帰納段階

三角数 T(n) は 0 から n までの和です。T(n+1) = T(n) + (n+1) という再帰式を使い、次の対角線の開始位置を調べます。

途中で `2 * (TextII.tri n + (n + 1)) = 2 * TextII.tri n + 2 * (n + 1)` が分かると、どの条件に使えるでしょうか。

```lean
example (n : ℕ) (ih : 2 * TextII.tri n = n * (n + 1)) : 2 * TextII.tri (n + 1) = (n + 1) * (n + 1 + 1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
次の三角数は直前の値に n + 1 を足した数です。2 倍して帰納仮定を使うと n(n + 1) + 2(n + 1) が (n + 1)(n + 2) にまとまります。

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

三角数の公式を自然数の割り算を使わずに表すため、両辺を 2 倍した形で証明します。

```lean
example (n : ℕ) : 2 * TextII.tri n = n * (n + 1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
n = 0 のとき両辺はともに 0 である。2T(n) = n(n+1) と仮定すれば、2T(n+1) = n(n+1)+2(n+1) = (n+1)(n+2) となるので、数学的帰納法で公式が従う。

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

三角数 T(n) は 0 から n までの和です。T(n+1) = T(n) + (n+1) という再帰式を使い、次の対角線の開始位置を調べます。

隣り合う自然数の比較に帰着します。

```lean
example : Monotone TextII.tri := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
三角数は次の段階で正の数を足して得られます。したがって添字が増えても値が減ることはなく、異なる対角線の開始位置を比較できます。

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

組 (a,b) を a+b が同じ対角線にまとめます。その行の先頭番号は T(a+b)、行内の位置は a です。

等号の両辺を定義どおりに計算して、どの段階で同じ式になるか確認しましょう。

```lean
example : TextII.diagCode (1, 2) = 7 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
(1, 2) は成分の和が 3 の対角線にあります。開始番号は第 3 三角数の 6、そこから第一成分の 1 だけ進むので番号は 7 です。

### Lean での証明

```lean
example : TextII.diagCode (1, 2) = 7 := by
  rfl
```

</details>

## 第23問　異なる対角線の番号は重ならない

組 (a,b) を a+b が同じ対角線にまとめます。その行の先頭番号は T(a+b)、行内の位置は a です。

途中で `TextII.tri (a + b + 1) ≤ TextII.tri (c + d)` が分かると、どの条件に使えるでしょうか。

```lean
example (a b c d : ℕ) (h : a + b < c + d) : TextII.diagCode (a, b) < TextII.diagCode (c, d) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
和が n の対角線では最初の番号に高々 n を加えます。次の対角線は n + 1 だけ先から始まるため、異なる対角線の範囲は重なりません。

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

組 (a,b) を a+b が同じ対角線にまとめます。その行の先頭番号は T(a+b)、行内の位置は a です。

途中で `TextII.diagCode (a, b) < TextII.diagCode (c, d)` が分かると、どの条件に使えるでしょうか。

```lean
example (a b c d : ℕ) (h : TextII.diagCode (a, b) = TextII.diagCode (c, d)) : a + b = c + d := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
異なる対角線では番号の範囲が離れています。したがって番号が一致する二組では、まず成分の和が一致しなければなりません。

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

組 (a,b) を a+b が同じ対角線にまとめます。その行の先頭番号は T(a+b)、行内の位置は a です。

途中で `a + b = c + d` が分かると、どの条件に使えるでしょうか。

```lean
example : Function.Injective TextII.diagCode := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
成分の和が同じなら開始番号も同じです。番号から開始番号を引けば第一成分が決まり、和から第二成分も復元できます。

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

## 第26問　全射性の準備：次の対角線へ

組 (a,b) の次は、b が正なら右隣の (a+1,b−1) です。b が 0 なら次の対角線の先頭に移ります。この規則で飛ばす番号がないか調べます。

式を整理して `TextII.tri (0 + (a + 1)) + 0 = k + 1` という形で考えてみましょう。

```lean
example (a k : ℕ) (h : TextII.diagCode (a, 0) = k) : TextII.diagCode (0, a + 1) = k + 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
(a, 0) はその対角線の最後の点です。次の対角線の最初の点 (0, a + 1) に移ると、番号はちょうど一つ増えます。

### Lean での証明

```lean
example (a k : ℕ) (h : TextII.diagCode (a, 0) = k) : TextII.diagCode (0, a + 1) = k + 1 := by
  change TextII.tri (a + 0) + a = k at h
  change TextII.tri (0 + (a + 1)) + 0 = k + 1
  simp only [Nat.add_zero, Nat.zero_add] at h ⊢
  change TextII.tri a + (a + 1) = k + 1
  omega
```

</details>

## 第27問　全射性の準備：同じ対角線を進む

組 (a,b) の次は、b が正なら右隣の (a+1,b−1) です。b が 0 なら次の対角線の先頭に移ります。この規則で飛ばす番号がないか調べます。

式を整理して `TextII.tri (a + 1 + b) + (a + 1) = k + 1` という形で考えてみましょう。

```lean
example (a b k : ℕ) (h : TextII.diagCode (a, b + 1) = k) : TextII.diagCode (a + 1, b) = k + 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
(a, b + 1) から (a + 1, b) に移っても成分の和は変わりません。同じ対角線上で第一成分が 1 増える分だけ番号も増えます。

### Lean での証明

```lean
example (a b k : ℕ) (h : TextII.diagCode (a, b + 1) = k) : TextII.diagCode (a + 1, b) = k + 1 := by
  change TextII.tri (a + (b + 1)) + a = k at h
  change TextII.tri (a + 1 + b) + (a + 1) = k + 1
  have hs : a + 1 + b = a + (b + 1) := by omega
  rw [hs]
  omega
```

</details>

## 第28問　全射性：帰納段階

組 (a,b) の次は、b が正なら右隣の (a+1,b−1) です。b が 0 なら次の対角線の先頭に移ります。この規則で飛ばす番号がないか調べます。

第二成分が0か後続かに分けます。

```lean
example (k : ℕ) (ih : ∃ p : ℕ × ℕ, TextII.diagCode p = k) : ∃ p : ℕ × ℕ, TextII.diagCode p = k + 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
番号 k の点の第二成分が 0 なら次の対角線へ、正なら同じ対角線の隣へ進めます。どちらの場合も k + 1 の点が見つかります。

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

組 (a,b) の次は、b が正なら右隣の (a+1,b−1) です。b が 0 なら次の対角線の先頭に移ります。この規則で飛ばす番号がないか調べます。

式を整理して `∀ (b : ℕ), ∃ a, TextII.diagCode a = b` という形で考えてみましょう。

```lean
example : Function.Surjective TextII.diagCode := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
(0, 0) が番号 0 を実現します。ある番号の点から次の番号の点を作れるので、帰納法によりすべての自然数が現れます。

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

組 (a,b) の次は、b が正なら右隣の (a+1,b−1) です。b が 0 なら次の対角線の先頭に移ります。この規則で飛ばす番号がないか調べます。

ここで示すのは `TextII.CountablyInfinite (ℕ × ℕ)` です。

```lean
example : TextII.CountablyInfinite (ℕ × ℕ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二つの座標の和が等しい組を一列に並べ、和の小さい列から順に番号を付ける。列内でも列をまたいでも重複がなく、次の番号に必ず進める。よって番号付けは全単射で、逆にたどれば全ての組を列挙できる。

### Lean での証明

```lean
example : TextII.CountablyInfinite (ℕ × ℕ) := by
  exact ⟨TextII.diagEquiv.symm⟩
```

</details>

## 第31問　最初の番号に対応する値

同じ値が何度も現れる列挙から単射を作るには、各値が最初に現れる番号を選びます。値の存在と最小性を区別しましょう。

ここで示すのは `e (TextII.firstIndex e he a) = a` です。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) : e (TextII.firstIndex e he a) = a := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
値 y が列挙に登場するなら、その最初の番号も y を与える番号の一つです。番号をもう一度列挙写像に入れれば y が復元されます。

### Lean での証明

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) : e (TextII.firstIndex e he a) = a := by
  classical
  unfold TextII.firstIndex
  exact Nat.find_spec (he a)
```

</details>

## 第32問　最初の番号の最小性

同じ値が何度も現れる列挙から単射を作るには、各値が最初に現れる番号を選びます。値の存在と最小性を区別しましょう。

ここで示すのは `TextII.firstIndex e he a ≤ n` です。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) (n : ℕ) (hn : e n = a) : TextII.firstIndex e he a ≤ n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
y が現れる番号のうち最小のものを選んだので、y が現れるほかのどの番号と比べてもそれ以下です。ここで自然数の整列性を使います。

### Lean での証明

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) (a : α) (n : ℕ) (hn : e n = a) : TextII.firstIndex e he a ≤ n := by
  classical
  unfold TextII.firstIndex
  exact Nat.find_min' (he a) hn
```

</details>

## 第33問　最初の番号を取る写像は単射

同じ値が何度も現れる列挙から単射を作るには、各値が最初に現れる番号を選びます。値の存在と最小性を区別しましょう。

途中で `e (TextII.firstIndex e he a) = e (TextII.firstIndex e he b)` が分かると、どの条件に使えるでしょうか。

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Function.Injective (TextII.firstIndex e he) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの値が同じ最初の番号を持てば、その番号での列挙の値にどちらも等しくなります。重複を許した列挙から単射が得られました。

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

同じ値が何度も現れる列挙から単射を作るには、各値が最初に現れる番号を選びます。値の存在と最小性を区別しましょう。

ここで示すのは `Countable α` です。

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Countable α := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
全射による列挙ならどの元も少なくとも一度は現れます。元ごとに最初の出現番号を割り当てれば、異なる元には異なる番号が付きます。

### Lean での証明

```lean
example {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Countable α := by
  exact Function.Injective.countable (TextII.firstIndexInj e he)
```

</details>

## 第35問　可算集合の像は可算

同じ値が何度も現れる列挙から単射を作るには、各値が最初に現れる番号を選びます。値の存在と最小性を区別しましょう。

ここで示すのは `(range f).Countable` です。

```lean
example {α β : Type*} [Countable α] (f : α → β) : (Set.range f).Countable := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
定義域の元を自然数で区別し、像の各元には、それを出力する入力に付いた番号のうち最小のものを割り当てる。番号が一致すれば入力も出力も等しい。したがって像は可算である。

### Lean での証明

```lean
example {α β : Type*} [Countable α] (f : α → β) : (Set.range f).Countable := by
  exact Function.Surjective.countable (TextII.toRangeSurjective f)
```

</details>

## 第36問　非空集合の可算性と列挙

同じ値が何度も現れる列挙から単射を作るには、各値が最初に現れる番号を選びます。値の存在と最小性を区別しましょう。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。

```lean
example (α : Type*) [Nonempty α] : Countable α ↔ ∃ e : ℕ → α, Function.Surjective e := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
空でない可算集合なら、未使用の番号を一つの固定した元に割り当てて列挙できます。逆に列挙があれば最初の出現番号で可算性が従います。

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

同じ値が何度も現れる列挙から単射を作るには、各値が最初に現れる番号を選びます。値の存在と最小性を区別しましょう。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。

```lean
example : ¬ Nonempty (ℕ → Fin 0) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自然数から空集合へ写像があると、0 に対する出力が空集合の元になります。これが列挙による特徴付けに非空性が要る理由です。

### Lean での証明

```lean
example : ¬ Nonempty (ℕ → Fin 0) := by
  intro h
  rcases h with ⟨e⟩
  exact Fin.elim0 (e 0)
```

</details>

## 第38問　正の自然数を正の有理数に変換する

有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

ここで示すのは `0 < ↑↑n` です。

```lean
example (n : TextII.PosNat) : (0 : ℚ) < (n.val : ℚ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の自然数を有理数として読んでも 0 との大小関係は保たれます。特に分母として使うとき、0 で割る心配はありません。

### Lean での証明

```lean
example (n : TextII.PosNat) : (0 : ℚ) < (n.val : ℚ) := by
  exact_mod_cast n.property
```

</details>

## 第39問　正の有理数の分子は正

有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

途中で `0 < ↑(↑r).den` が分かると、どの条件に使えるでしょうか。

```lean
example (r : TextII.PosRat) : 0 < r.val.num := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
有理数の標準的な分母は正です。分数全体が正なら、分母を掛けて得られる分子も正になります。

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

有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

途中で `0 < (↑r).num` が分かると、どの条件に使えるでしょうか。

```lean
example : Function.Surjective TextII.posFraction := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の有理数は正の分子と正の分母を持ちます。これらを組にして分数写像に入れれば、指定された値を復元できます。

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

有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

ここで示すのは `Countable TextII.PosRat` です。

```lean
example : Countable TextII.PosRat := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の自然数の組は可算で、その組から正の有理数をすべて作れます。分数の表し方が重複しても、全射なので可算性は保たれます。

### Lean での証明

```lean
example : Countable TextII.PosRat := by
  exact Function.Surjective.countable TextII.posFractionSurj
```

</details>

## 第42問　符号付き分数写像は全射

有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

終域の元を先に固定します。それに写る入力を具体的にどう選ぶかがポイントです。

```lean
example : Function.Surjective TextII.fraction := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
分子に負の整数と 0 も許せば、分母を正に保ったまま任意の有理数を表せます。各有理数の分子と分母が原像です。

### Lean での証明

```lean
example : Function.Surjective TextII.fraction := by
  intro r
  refine ⟨(r.num, ⟨r.den, r.den_pos⟩), ?_⟩
  exact Rat.num_div_den r
```

</details>

## 第43問　有理数全体は可算

有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

ここで示すのは `Countable ℚ` です。

```lean
example : Countable ℚ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
整数と正の自然数の組を列挙し、それぞれを分数にすれば有理数全体を尽くせます。同じ有理数が何回現れても構いません。

### Lean での証明

```lean
example : Countable ℚ := by
  exact Function.Surjective.countable TextII.fractionSurj
```

</details>

## 第44問　自然数から有理数への単射

有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

二つの入力に対して出力が等しいと仮定します。出力のどの情報から元の入力を復元できるでしょうか。

```lean
example : Function.Injective (fun n : ℕ => (n : ℚ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自然数 n を分母 1 の有理数と見ると、異なる自然数は異なる値に移ります。有理数全体が少なくとも自然数と同じだけ大きいことが分かります。

### Lean での証明

```lean
example : Function.Injective (fun n : ℕ => (n : ℚ)) := by
  intro a b h
  change (a : ℚ) = (b : ℚ) at h
  exact_mod_cast h
```

</details>

## 第45問　有理数は可算無限

有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

有理数から自然数への単射を得ます。

```lean
example : TextII.CountablyInfinite ℚ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
有理数の可算性から有理数を自然数へ送る単射が得られる。逆に自然数は分母 1 の有理数として埋め込める。両方向の単射に Schröder–Bernstein の定理を使うと、自然数から有理数への全単射を得る。

### Lean での証明

```lean
example : TextII.CountablyInfinite ℚ := by
  letI : Countable ℚ := TextII.rationalsCountable
  rcases Countable.exists_injective_nat ℚ with ⟨f, hf⟩
  rcases TextII.schroederBernstein (fun n : ℕ => (n : ℚ)) f TextII.natRatInj hf with ⟨g, hg⟩
  exact ⟨Equiv.ofBijective g hg⟩
```

</details>

## 第46問　有理数の稠密性

有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。

```lean
example (a b : ℚ) (h : a < b) : ∃ c : ℚ, a < c ∧ c < b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
異なる二つの有理数の間には、その平均という別の有理数があります。稠密であることと自然数で番号を付けられることは両立します。

### Lean での証明

```lean
example (a b : ℚ) (h : a < b) : ∃ c : ℚ, a < c ∧ c < b := by
  refine ⟨(a + b) / 2, ?_, ?_⟩
  linarith
  linarith
```

</details>

## 第47問　可算個の可算集合の和

可算個の列挙を一つの表と見ます。行の番号と行の中の位置の組を一つの自然数で表せることを使います。

ここで示すのは `(⋃ i, A i).Countable` です。

```lean
example {α ι : Type*} [Countable ι] (A : ι → Set α) (hA : ∀ i, (A i).Countable) : (⋃ i, A i).Countable := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
各集合の元を自然数で区別する番号付けを選び、添字にも番号を付ける。和集合の元には、それを含む最初の行の番号と行内の番号の組を割り当てる。この組で元を区別でき、自然数の組全体も可算である。

### Lean での証明

```lean
example {α ι : Type*} [Countable ι] (A : ι → Set α) (hA : ∀ i, (A i).Countable) : (⋃ i, A i).Countable := by
  exact Set.countable_iUnion hA
```

</details>

## 第48問　依存する直積から和集合への全射

可算個の列挙を一つの表と見ます。行の番号と行の中の位置の組を一つの自然数で表せることを使います。

終域の元を先に固定します。それに写る入力を具体的にどう選ぶかがポイントです。

```lean
example {α : Type*} (A : ℕ → Set α) : Function.Surjective (TextII.unionMap A) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
和集合の元には所属先の添字が少なくとも一つあります。その添字と元を組にしてから添字を忘れれば、指定した元に戻ります。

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

番号を 3 個ずつの組に分けます。3 で割った商は組の番号、余りはその組内の位置です。割った余りは `Fin 3` の元として使えます。

途中で `↑r < 3` が分かると、どの条件に使えるでしょうか。

```lean
example : Function.Injective TextII.block3 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
3a+r という番号を 3 で割ると、0 ≤ r < 3 だから商 a と余り r が復元できる。二つの番号が等しければ商も余りもそれぞれ等しいため、元の組が一致する。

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

番号を 3 個ずつの組に分けます。3 で割った商は組の番号、余りはその組内の位置です。割った余りは `Fin 3` の元として使えます。

途中で `m % 3 < 3` が分かると、どの条件に使えるでしょうか。

```lean
example : Function.Surjective TextII.block3 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の自然数 m を 3 で割る。商を a、余りを r とすれば r は 0, 1, 2 のどれかであり、組 (a,r) の番号は 3a+r = m である。したがって全射である。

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

## 第51問　可算無限性

番号を 3 個ずつの組に分けます。3 で割った商は組の番号、余りはその組内の位置です。割った余りは `Fin 3` の元として使えます。

ここで示すのは `TextII.CountablyInfinite (ℕ × Fin 3)` です。

```lean
example : TextII.CountablyInfinite (ℕ × Fin 3) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
組 (a,r) を 3a+r に送ると、商と余りの一意性から単射となり、除法によりすべての自然数が現れる。この全単射の逆が自然数から組全体への列挙を与える。

### Lean での証明

```lean
example : TextII.CountablyInfinite (ℕ × Fin 3) := by
  exact ⟨(Equiv.ofBijective TextII.block3 ⟨TextII.block3Inj, TextII.block3Surj⟩).symm⟩
```

</details>

## 第52問　分母固定の集合は可算

正の分母を一つ固定すると、分子は整数を順に並べれば尽くせます。分母の番号と分子の番号を合わせれば有理数全体を扱えます。

式を整理して `(range fun p => ↑p / ↑↑q).Countable` という形で考えてみましょう。

```lean
example (q : TextII.PosNat) : (TextII.denominatorRow q).Countable := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
正の分母 q を固定し、整数 z を z/q に送る。この写像の像が指定された行に等しい。整数全体は可算であり、可算集合の像も可算なので、この行は可算である。

### Lean での証明

```lean
example (q : TextII.PosNat) : (TextII.denominatorRow q).Countable := by
  unfold TextII.denominatorRow
  exact TextII.countableRange (fun p : ℤ => (p : ℚ) / (q.val : ℚ))
```

</details>

## 第53問　すべての分母の和集合

正の分母を一つ固定すると、分子は整数を順に並べれば尽くせます。分母の番号と分子の番号を合わせれば有理数全体を扱えます。

集合の等号を所属条件の同値に帰着します。

```lean
example : (⋃ q : TextII.PosNat, TextII.denominatorRow q) = Set.univ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の有理数には正の分母と整数の分子がある。したがって自分の分母を添字とする行に属する。逆にどの行の元も有理数なので、すべての行の和集合は有理数全体に一致する。

### Lean での証明

```lean
example : (⋃ q : TextII.PosNat, TextII.denominatorRow q) = Set.univ := by
  apply Set.ext
  intro r
  constructor
  intro hr
  exact Set.mem_univ r
  intro hr
  apply Set.mem_iUnion.mpr
  exact ⟨⟨r.den, r.den_pos⟩, ⟨r.num, Rat.num_div_den r⟩⟩
```

</details>

## 第54問　可算和による有理数の可算性

正の分母を一つ固定すると、分子は整数を順に並べれば尽くせます。分母の番号と分子の番号を合わせれば有理数全体を扱えます。

途中で `(⋃ i, TextII.denominatorRow i).Countable` が分かると、どの条件に使えるでしょうか。

```lean
example : Countable ℚ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
正の分母は可算個しかなく、分母を一つ固定した行も可算である。可算個の可算集合の和は可算だから、これらの行を合わせて得られる有理数全体は可算である。

### Lean での証明

```lean
example : Countable ℚ := by
  have h := TextII.countableUnion TextII.denominatorRow TextII.denominatorRowCountable
  rw [TextII.denominatorUnion] at h
  exact Set.countable_univ_iff.mp h
```

</details>

## 第55問　共通列挙規則の全射性

正の分母を一つ固定すると、分子は整数を順に並べれば尽くせます。分母の番号と分子の番号を合わせれば有理数全体を扱えます。

式を整理して `↑(TextII.intEquiv.symm (TextII.intEquiv r.num)) / ↑r.den = r` という形で考えてみましょう。

```lean
example : Function.Surjective (fun p : TextII.PosNat × ℕ => TextII.commonEnumeration p.1 p.2) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
有理数 r の分母を第一の入力に、分子を整数の番号付けで変換した番号を第二の入力に選ぶ。番号を整数へ戻すと元の分子を得るため、出力は r に一致する。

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

数学的議論では共通規則により可算選択を回避します。このLeanコード全体が選択公理に依存しないという意味ではありません。

```lean
example : Countable ℚ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の分母を指定し、整数の列挙から分子を選べばすべての有理数を作れます。分母ごとに同じ規則を使えるため、二つの番号で全体を列挙できます。

### Lean での証明

```lean
example : Countable ℚ := by
  exact Function.Surjective.countable TextII.commonEnumerationSurj
```

</details>
