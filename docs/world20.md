# 第20回　非可算集合

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全44問。対角線論法と三進符号による単射から実数の非可算性を導くことが目標です。各問の解答は必要なときだけ開いてください。

[三進符号と級数の評価](series.md) に、ゲームで使う評価の導出をまとめています。

[通常の Lean で試す補充教材](../Test/World20Supplement.lean)

## 第1問　0–1無限列の成分

`BitSeq` は `ℕ → Bool` の別名です。自然数 n が列の位置、`zeroSeq n` がその成分です。

```lean
example (n : ℕ) : TextII.zeroSeq n = false := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
零列では、どの添字に対しても出力は `false` です。無限列全体を一つの関数として指定するには、このように各成分を決めれば十分です。

### Lean での証明

```lean
example (n : ℕ) : TextII.zeroSeq n = false := by
  rfl
```

</details>

## 第2問　交互に現れる0と1

`BitSeq` は自然数から `Bool` への関数です。0 番目から順に `false` と `true` をそれぞれ 0 と 1 のように読んでください。

二つの成分を確認するため連言を分解します。

```lean
example : TextII.alternatingSeq 0 = false ∧ TextII.alternatingSeq 1 = true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
最初の二項は添字 0 と 1 に対応します。偶数位置が `false`、奇数位置が `true` という規則から、この二項の違いが分かります。

### Lean での証明

```lean
example : TextII.alternatingSeq 0 = false ∧ TextII.alternatingSeq 1 = true := by
  constructor
  decide
  decide
```

</details>

## 第3問　0–1無限列全体は空でない

`BitSeq` は自然数から `Bool` への関数です。0 番目から順に `false` と `true` をそれぞれ 0 と 1 のように読んでください。

ここで示すのは `Nonempty TextII.BitSeq` です。

```lean
example : Nonempty TextII.BitSeq := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
無限列の全体が空でないことには、一列を具体的に与えれば十分です。すべての成分を `false` とする零列が使えます。

### Lean での証明

```lean
example : Nonempty TextII.BitSeq := by
  exact ⟨TextII.zeroSeq⟩
```

</details>

## 第4問　反転した値は元と異なる

`BitSeq` は自然数から `Bool` への関数です。0 番目から順に `false` と `true` をそれぞれ 0 と 1 のように読んでください。

ここで示すのは `(!b) ≠ b` です。

```lean
example (b : Bool) : (!b) ≠ b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`false` を反転すると `true`、`true` を反転すると `false` です。どちらの値でも必ず違いが生じることが対角線論法の鍵です。

### Lean での証明

```lean
example (b : Bool) : (!b) ≠ b := by
  cases b <;> decide
```

</details>

## 第5問　対角成分の反転

f n は第n番目の列全体、f n n はその第n成分です。列の番号と成分の番号を区別しましょう。

```lean
example (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f n ≠ f n n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第 n 行の n 番目の値は `false` または `true` である。対角列の n 番目ではこの値を反転してある。どちらの場合も反転後の値は元の値と異なる。

### Lean での証明

```lean
example (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f n ≠ f n n := by
  change (!(f n n)) ≠ f n n
  exact TextII.flipNe (f n n)
```

</details>

## 第6問　対角線で作った列は各列と異なる

列挙 f を表と見ます。第 n 行の第 n 成分が `f n n` です。この位置だけは必ず違うように、新しい列の第 n 成分を決めます。

途中で `TextII.diagonal f n = f n n` が分かると、どの条件に使えるでしょうか。

```lean
example (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f ≠ f n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
作った列と第 n 列を比べると、第 n 成分だけは必ず異なります。列全体が違うことを示すには、この一か所の不一致で十分です。

### Lean での証明

```lean
example (f : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal f ≠ f n := by
  intro h
  have hn : TextII.diagonal f n = f n n := congrArg (fun s : TextII.BitSeq => s n) h
  exact TextII.exercise20_3 f n hn
```

</details>

## 第7問　どの列挙も全射ではない

列挙 f を表と見ます。第 n 行の第 n 成分が `f n n` です。この位置だけは必ず違うように、新しい列の第 n 成分を決めます。

対角線で作った列にも原像があるはずです。

```lean
example (f : ℕ → TextII.BitSeq) : ¬ Function.Surjective f := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
列挙が全射なら、対角線を反転した列もどこかに現れます。その番号で両者の成分が必ず食い違うため、全射という仮定が崩れます。

### Lean での証明

```lean
example (f : ℕ → TextII.BitSeq) : ¬ Function.Surjective f := by
  intro hf
  rcases hf (TextII.diagonal f) with ⟨n, hn⟩
  exact TextII.diagonalNe f n hn.symm
```

### 途中結果に名前を付ける場合

`hf` を反転対角列に適用して得られるのは、その列がどこかの行に現れるという存在命題です。`hpre` と名付け、行番号とその行の等式を取り出します。

上の証明の `rcases` の一行を、次の二行に置き換えられます。

```lean
have hpre := hf (TextII.diagonal f)
rcases hpre with ⟨n, hn⟩
```

</details>

## 第8問　0–1無限列全体は非可算

列挙 f を表と見ます。第 n 行の第 n 成分が `f n n` です。この位置だけは必ず違うように、新しい列の第 n 成分を決めます。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。

```lean
example : ¬ Countable TextII.BitSeq := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
すべての二値列を列挙できると仮定し、第 n 行の n 番目を反転して新しい列を作る。この列は、どの第 n 行とも n 番目で異なる。列挙に漏れが生じるので仮定に反する。

### Lean での証明

```lean
example : ¬ Countable TextII.BitSeq := by
  intro hc
  letI : Nonempty TextII.BitSeq := TextII.bitsNonempty
  rcases (TextII.countableIffEnumeration TextII.BitSeq).mp hc with ⟨f, hf⟩
  exact TextII.noSurjBitSeq f hf
```

### 途中結果に名前を付ける場合

可算性から列挙を得るところと、具体的な列挙を一つ選ぶところを分けます。`henum` は列挙できるという証明で、`f` が実際の列挙です。

上の証明の `rcases` の一行を、次の二行に置き換えられます。

```lean
have henum := (TextII.countableIffEnumeration TextII.BitSeq).mp hc
rcases henum with ⟨f, hf⟩
```

</details>

## 第9問　非可算性は単射の終域に伝わる

可算な集合に単射で入る集合も可算です。ここではその対偶を使い、非可算性をより大きい集合に移します。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (ha : ¬ Countable α) : ¬ Countable β := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
終域に自然数の番号を付けられるなら、単射を通して定義域にも重複のない番号が付きます。定義域が非可算なら、終域も非可算です。

### Lean での証明

```lean
example {α β : Type*} (f : α → β) (hf : Function.Injective f) (ha : ¬ Countable α) : ¬ Countable β := by
  intro hb
  letI : Countable β := hb
  exact ha (TextII.countableOfInj f hf)
```

</details>

## 第10問　実数に変換した桁の範囲

ここからは解析学の先取りです。二進級数には 0.1000… と 0.0111… の一致があるため、三進級数の桁0と2を使います。

```lean
example (b : Bool) : 0 ≤ TextII.digit b ∧ TextII.digit b ≤ 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二値を実数の 0 と 1 に読み替えると、どちらの場合も 0 以上 1 以下です。この一様な範囲を使って級数の各項を評価します。

### Lean での証明

```lean
example (b : Bool) : 0 ≤ TextII.digit b ∧ TextII.digit b ≤ 1 := by
  cases b <;> norm_num [TextII.digit]
```

</details>

## 第11問　幾何級数の収束

公比が 1/3 の等比級数を考えます。`Summable` は級数が総和可能であることを表します。公比が 0 以上 1 未満なら収束するという定理を使えます。

```lean
example : Summable (fun n : ℕ => (1 / 3 : ℝ)^n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
公比 1/3 は 0 以上 1 未満です。したがって等比級数の収束定理から、初項 1、公比 1/3 の級数は収束します。

### Lean での証明

```lean
example : Summable (fun n : ℕ => (1 / 3 : ℝ)^n) := by
  apply TextII.geometricConverges
  norm_num
  norm_num
```

</details>

## 第12問　重みの級数も収束する

第 n 桁に 1 を置いたときの寄与を `weight n` と書き、(2/3)(1/3)ⁿ と定めます。添字は 0 からです。

```lean
example : Summable TextII.weight := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
重みの部分和は対応する等比級数の部分和の 2/3 倍です。もとの部分和に極限があるので、定数倍した部分和にも極限があります。

### Lean での証明

```lean
example : Summable TextII.weight := by
  exact TextII.scaleSeries (2 / 3) TextII.geoSummable
```

</details>

## 第13問　重みの非負性

桁を増やしたときに値が小さくならないことを確かめるため、重みの符号を調べます。`positivity` は積やべきの符号を因子の符号から確かめる操作です。

```lean
example (n : ℕ) : 0 ≤ TextII.weight n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
公比 1/3 は正なので、n = 0 の場合も含めて (1/3)ⁿ は正です。正の係数 2/3 を掛けた重みも正であり、特に 0 以上です。

### Lean での証明

```lean
example (n : ℕ) : 0 ≤ TextII.weight n := by
  unfold TextII.weight
  positivity
```

</details>

## 第14問　三進級数の各項は非負

`bitTerm s n` は、重みと第 n 成分の値の積です。成分を実数に直した値は 0 か 1 です。

```lean
example (s : TextII.BitSeq) (n : ℕ) : 0 ≤ TextII.bitTerm s n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
重みは非負で、桁の値も 0 または 1 なので非負です。二つの非負の数を掛けた各項は非負です。

### Lean での証明

```lean
example (s : TextII.BitSeq) (n : ℕ) : 0 ≤ TextII.bitTerm s n := by
  apply mul_nonneg
  exact TextII.weightNonneg n
  exact (TextII.digitBounds (s n)).1
```

</details>

## 第15問　三進級数の各項は重み以下

どの二値列でも、すべての桁が 1 の列より大きな値は作れません。その事実を一つの桁について証明します。

```lean
example (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s n ≤ TextII.weight n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第 n 桁の値は 1 以下です。重みが非負なので、それを両辺に掛けると第 n 項は重みの 1 倍以下、つまり重み以下になります。

### Lean での証明

```lean
example (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s n ≤ TextII.weight n := by
  have hd := (TextII.digitBounds (s n)).2
  have hw := TextII.weightNonneg n
  have h := mul_le_mul_of_nonneg_left hd hw
  rw [mul_one] at h
  exact h
```

</details>

## 第16問　比較判定法で三進級数の収束を示す

比較判定法を使います。収束する非負の級数で各項を上から押さえられれば、元の非負項級数も収束します。

```lean
example (s : TextII.BitSeq) : Summable (TextII.bitTerm s) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
三進符号の各項は 0 以上で、同じ番号の重み以下です。重みの級数は収束するので、比較判定法から、任意の列の三進級数が収束します。

### Lean での証明

```lean
example (s : TextII.BitSeq) : Summable (TextII.bitTerm s) := by
  apply TextII.compareSeries TextII.weightSummable
  exact TextII.termNonneg s
  exact TextII.termLe s
```

</details>

## 第17問　重みの無限和は1

`∑'` は無限和を表します。初項 c、公比 r の等比級数の和は、0 ≤ r < 1 のとき c/(1−r) です。

```lean
example : (∑' n : ℕ, TextII.weight n) = 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
すべての重みを足すと、初項 2/3、公比 1/3 の等比級数の和になります。公比が 1 未満なので和の公式を使えて、(2/3)/(1−1/3) = 1 です。

### Lean での証明

```lean
example : (∑' n : ℕ, TextII.weight n) = 1 := by
  unfold TextII.weight
  rw [TextII.geometricTotal (2 / 3) (r := 1 / 3) (by norm_num) (by norm_num)]
  norm_num
```

</details>

## 第18問　三進級数の値は0以上1以下

二値列 s の各項を足した数を `ternary s` とします。これが閉区間 [0,1] に入ることを、収束する二つの級数の比較から示します。

```lean
example (s : TextII.BitSeq) : 0 ≤ TextII.ternary s ∧ TextII.ternary s ≤ 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
三進級数と重みの級数は収束します。各項は 0 と対応する重みの間にあるので、和をとっても 0 以上、重みの和以下です。重みの和は 1 なので主張を得ます。

### Lean での証明

```lean
example (s : TextII.BitSeq) : 0 ≤ TextII.ternary s ∧ TextII.ternary s ≤ 1 := by
  apply TextII.boundSeries (TextII.termSummable s) TextII.weightSummable TextII.weightSum
  exact TextII.termNonneg s
  exact TextII.termLe s
```

</details>

## 第19問　尾部の第n成分

`tailSeq s` は s から先頭を一つ除いた列です。元の添字 1, 2, 3 は新しい列のどの添字になるでしょうか。

等号の両辺を定義どおりに計算して、どの段階で同じ式になるか確認しましょう。

```lean
example (s : TextII.BitSeq) (n : ℕ) : TextII.tailSeq s n = s (n + 1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
先頭を取り除くと、尾部の第 n 成分は元の第 n + 1 成分です。この添字のずれが三進級数の重みの 1/3 倍に対応します。

### Lean での証明

```lean
example (s : TextII.BitSeq) (n : ℕ) : TextII.tailSeq s n = s (n + 1) := by
  rfl
```

</details>

## 第20問　添字を一つずらした項

先頭を除いた列の第 n 成分は、もとの第 n+1 成分です。成分の値は同じでも、位置に応じて重みが変わります。

```lean
example (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s (n + 1) = (1 / 3 : ℝ) * TextII.bitTerm (TextII.tailSeq s) n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
尾部の第 n 桁の重みは (2/3)(1/3)ⁿ です。元の列では同じ桁が一つ右にあり、重みはその 1/3 倍です。よって元の第 n+1 項は尾部の第 n 項の 1/3 倍です。

### Lean での証明

```lean
example (s : TextII.BitSeq) (n : ℕ) : TextII.bitTerm s (n + 1) = (1 / 3 : ℝ) * TextII.bitTerm (TextII.tailSeq s) n := by
  simp only [TextII.bitTerm, TextII.weight, TextII.tailSeq, pow_succ]
  ring
```

</details>

## 第21問　尾部の級数の和

前問で得た各項の関係を和に移します。比較する相手は、先頭を取り除いた新しい列の三進級数です。

```lean
example (s : TextII.BitSeq) : (∑' n : ℕ, TextII.bitTerm s (n + 1)) = (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
尾部の三進級数は収束します。もとの第 n+1 項は尾部の第 n 項の 1/3 倍です。すべての項を足して係数を外に出すと、求める和は尾部の値の 1/3 倍になります。

### Lean での証明

```lean
example (s : TextII.BitSeq) : (∑' n : ℕ, TextII.bitTerm s (n + 1)) = (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  apply TextII.scaleTotal (TextII.termSummable (TextII.tailSeq s))
  exact TextII.termShift s
```

</details>

## 第22問　三進級数を先頭と尾部に分解する

先頭の桁だけを取り出し、残りの寄与を尾部の値で表します。次の問題ではこの分解式を使い、先頭の桁を数値から読み取ります。

```lean
example (s : TextII.BitSeq) : TextII.ternary s = (2 / 3 : ℝ) * TextII.digit (s 0) + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
収束する級数から先頭だけを取り出します。先頭は 2/3 と最初の桁の値の積です。残りは尾部の値の 1/3 倍だから、この二つを足せばもとの三進符号になります。

### Lean での証明

```lean
example (s : TextII.BitSeq) : TextII.ternary s = (2 / 3 : ℝ) * TextII.digit (s 0) + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) := by
  unfold TextII.ternary
  rw [TextII.firstTerm (TextII.termSummable s)]
  rw [TextII.tailSum s]
  simp [TextII.bitTerm, TextII.weight, TextII.ternary]
```

</details>

## 第23問　先頭が0なら値は1/3以下

三進符号で先頭の桁が 0 なら値は左の三分の一、2 なら右の三分の一に入ります。二つの区間のすき間を使って先頭を読み取ります。

区間の端の評価を適用します。尾部の上側の評価が残ります。

```lean
example (s : TextII.BitSeq) (h : s 0 = false) : TextII.ternary s ≤ 1 / 3 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
先頭が 0 のとき、その桁の寄与は 0 です。残りの列の値は 1 以下なので、全体はその 1/3 倍の 1/3 以下です。

### Lean での証明

```lean
example (s : TextII.BitSeq) (h : s 0 = false) : TextII.ternary s ≤ 1 / 3 := by
  rw [TextII.codingZeroPrefix s h]
  apply TextII.codingLowerThird
  exact (TextII.ternaryBounds (TextII.tailSeq s)).2
```

</details>

## 第24問　先頭が1なら値は2/3以上

三進符号で先頭の桁が 0 なら値は左の三分の一、2 なら右の三分の一に入ります。二つの区間のすき間を使って先頭を読み取ります。

区間の端の評価を適用します。尾部の下側の評価が残ります。

```lean
example (s : TextII.BitSeq) (h : s 0 = true) : 2 / 3 ≤ TextII.ternary s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
先頭が 1 のとき、三進符号の最初の項だけで 2/3 になります。残りはすべて非負なので、全体が 2/3 を下回ることはありません。

### Lean での証明

```lean
example (s : TextII.BitSeq) (h : s 0 = true) : 2 / 3 ≤ TextII.ternary s := by
  rw [TextII.codingOnePrefix s h]
  apply TextII.codingUpperThird
  exact (TextII.ternaryBounds (TextII.tailSeq s)).1
```

</details>

## 第25問　異なる先頭なら三進級数の値も異なる

三進符号で先頭の桁が 0 なら値は左の三分の一、2 なら右の三分の一に入ります。二つの区間のすき間を使って先頭を読み取ります。

途中で `TextII.ternary a ≤ 1 / 3` が分かると、どの条件に使えるでしょうか。

```lean
example (a b : TextII.BitSeq) (ha : a 0 = false) (hb : b 0 = true) : TextII.ternary a ≠ TextII.ternary b := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
先頭が異なる二列の値は、一方が 1/3 以下、他方が 2/3 以上です。後ろの桁をどのように選んでもこの差は埋まりません。

### Lean での証明

```lean
example (a b : TextII.BitSeq) (ha : a 0 = false) (hb : b 0 = true) : TextII.ternary a ≠ TextII.ternary b := by
  intro h
  have h₁ := TextII.headZeroUpper a ha
  have h₂ := TextII.headOneLower b hb
  linarith
```

</details>

## 第26問　値が等しければ先頭が等しい

三進符号で先頭の桁が 0 なら値は左の三分の一、2 なら右の三分の一に入ります。二つの区間のすき間を使って先頭を読み取ります。

ここで示すのは `a 0 = b 0` です。

```lean
example (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : a 0 = b 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
先頭が違えば値の範囲が離れます。したがって値の等しい二列は、少なくとも最初の成分が一致しています。

### Lean での証明

```lean
example (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : a 0 = b 0 := by
  cases ha : a 0 <;> cases hb : b 0
  rfl
  exact False.elim (TextII.headMixed a b ha hb h)
  exact False.elim (TextII.headMixed b a hb ha h.symm)
  rfl
```

</details>

## 第27問　値の一致は尾部でも維持される

三進符号で先頭の桁が 0 なら値は左の三分の一、2 なら右の三分の一に入ります。二つの区間のすき間を使って先頭を読み取ります。

途中で `a 0 = b 0` が分かると、どの条件に使えるでしょうか。

```lean
example (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : TextII.ternary (TextII.tailSeq a) = TextII.ternary (TextII.tailSeq b) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
値が等しい二列では先頭の寄与が同じです。両辺からその寄与を引いて 3 倍すると、尾部の値も等しくなります。

### Lean での証明

```lean
example (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : TextII.ternary (TextII.tailSeq a) = TextII.ternary (TextII.tailSeq b) := by
  have hh := TextII.headEq a b h
  rw [TextII.headTail a, TextII.headTail b, hh] at h
  exact TextII.codingCancelPrefix _ _ _ h
```

</details>

## 第28問　成分一致の帰納段階

帰納する対象は列の成分番号です。尾部にも仮定を使えるように、「どの二列を取っても」と量化したまま帰納します。

列を任意のものとして取り、値の等号を仮定します。

```lean
example (n : ℕ) (ih : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a (n + 1) = b (n + 1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
尾部同士にも値の一致が引き継がれます。尾部の第 n 成分に帰納仮定を使えば、元の二列の第 n + 1 成分が一致します。

### Lean での証明

```lean
example (n : ℕ) (ih : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a (n + 1) = b (n + 1) := by
  intro a b h
  have ht := TextII.tailEq a b h
  exact ih (TextII.tailSeq a) (TextII.tailSeq b) ht
```

</details>

## 第29問　数学的帰納法で全成分の一致を得る

「任意の二列について、符号が等しければ n 番目の値が等しい」を n に関する命題とします。`revert n` で n を戻し、`apply TextII.natInduction` で基底と帰納段階に分けましょう。二列を先に固定しないのは、尾部にも帰納法の仮定を使うためです。

```lean
example (n : ℕ) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第 0 成分は、符号が左右どちらの区間に入るかで決まる。符号が等しい二列から共通の先頭を除くと、尾部の符号も等しい。尾部に帰納法の仮定を使えば、その第 n 成分、すなわち元の第 n+1 成分が等しい。

### Lean での証明

```lean
example (n : ℕ) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n := by
  revert n
  apply TextII.natInduction
  exact TextII.headEq
  exact TextII.digitEqStep
```

</details>

## 第30問　三進級数による写像は単射

帰納する対象は列の成分番号です。尾部にも仮定を使えるように、「どの二列を取っても」と量化したまま帰納します。

二つの入力に対して出力が等しいと仮定します。出力のどの情報から元の入力を復元できるでしょうか。

```lean
example : Function.Injective TextII.ternary := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
値が等しいとき、任意の番号で二列の成分が一致すると分かりました。関数の外延性から列全体が一致し、三進符号の単射性が従います。

### Lean での証明

```lean
example : Function.Injective TextII.ternary := by
  intro a b h
  funext n
  exact TextII.digitEq n a b h
```

</details>

## 第31問　実数は非可算

二値列全体が非可算だと分かっています。実数や閉区間への単射を用意した今、もし終域が可算ならどうなるかを考えます。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。

```lean
example : ¬ Countable ℝ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
二値列全体から実数への三進符号は単射である。もし実数が可算なら、その単射の後に実数の番号付けを合成して二値列全体も可算になる。これは対角線論法で示した非可算性に反する。

### Lean での証明

```lean
example : ¬ Countable ℝ := by
  exact TextII.notCountableOfInj TextII.ternary TextII.ternaryInj TextII.bitSeqNotCountable
```

</details>

## 第32問　閉区間への写像も単射

二値列全体が非可算だと分かっています。実数や閉区間への単射を用意した今、もし終域が可算ならどうなるかを考えます。

途中で `TextII.ternary a = TextII.ternary b` が分かると、どの条件に使えるでしょうか。

```lean
example : Function.Injective TextII.ternaryInterval := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
出力を閉区間の元として扱っても、その実数値は変わりません。区間内の等式を実数の等式に戻せば、元の単射性が使えます。

### Lean での証明

```lean
example : Function.Injective TextII.ternaryInterval := by
  intro a b h
  have heq : TextII.ternary a = TextII.ternary b := congrArg (fun x : ↥(Set.Icc (0 : ℝ) 1) => x.val) h
  exact TextII.ternaryInj heq
```

</details>

## 第33問　閉区間 [0,1] は非可算

三進符号の値は 0 以上 1 以下でした。今度は終域をこの閉区間に絞っても単射であるという結果を使いましょう。

```lean
example : ¬ (Set.Icc (0 : ℝ) 1).Countable := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
閉区間が可算なら、二値列から閉区間への単射に閉区間の番号付けを続けて、二値列全体にも番号を付けられる。これは二値列の非可算性に反する。

### Lean での証明

```lean
example : ¬ (Set.Icc (0 : ℝ) 1).Countable := by
  exact TextII.notCountableOfInj TextII.ternaryInterval TextII.intervalInj TextII.bitSeqNotCountable
```

</details>

## 第34問　自然数から実数への単射

二値列全体が非可算だと分かっています。実数や閉区間への単射を用意した今、もし終域が可算ならどうなるかを考えます。

二つの入力に対して出力が等しいと仮定します。出力のどの情報から元の入力を復元できるでしょうか。

```lean
example : Function.Injective (fun n : ℕ => (n : ℝ)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自然数をそのまま実数として読めば、異なる自然数は異なる実数に移ります。これで自然数から実数への濃度の比較ができます。

### Lean での証明

```lean
example : Function.Injective (fun n : ℕ => (n : ℝ)) := by
  intro a b h
  change (a : ℝ) = (b : ℝ) at h
  exact_mod_cast h
```

</details>

## 第35問　自然数の濃度は実数の濃度より真に小さい

二値列全体が非可算だと分かっています。実数や閉区間への単射を用意した今、もし終域が可算ならどうなるかを考えます。

ここで示すのは `TextII.SizeLT ℕ ℝ` です。

```lean
example : TextII.SizeLT ℕ ℝ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自然数から実数には単射があります。仮に全単射もあれば実数は可算になってしまうので、濃度の不等号は厳密です。

### Lean での証明

```lean
example : TextII.SizeLT ℕ ℝ := by
  constructor
  exact TextII.sizeLEOfInj (fun n : ℕ => (n : ℝ)) TextII.natRealInj
  intro h
  rcases h with ⟨e⟩
  exact TextII.realsNotCountable (TextII.countableOfInj e.symm e.symm.injective)
```

</details>

## 第36問　実数内の有理数全体は可算

実数全体を有理数と無理数に分けます。一方の可算性と全体の非可算性を使うと、もう一方の大きさはどう制約されるでしょうか。

ここで示すのは `TextII.rationalReals.Countable` です。

```lean
example : TextII.rationalReals.Countable := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各有理数を実数に写すと、有理数として表せる実数をすべて尽くします。可算集合の像なので、実数の中に置いても可算です。

### Lean での証明

```lean
example : TextII.rationalReals.Countable := by
  letI : Countable ℚ := TextII.rationalsCountable
  exact TextII.countableRange (fun q : ℚ => (q : ℝ))
```

</details>

## 第37問　有理数と無理数の和は全実数

実数全体を有理数と無理数に分けます。一方の可算性と全体の非可算性を使うと、もう一方の大きさはどう制約されるでしょうか。

集合の等号を任意の元の所属の同値に帰着します。

```lean
example : TextII.rationalReals ∪ TextII.irrationalReals = Set.univ := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
実数 x が有理数として表せるかどうかで場合を分ける。表せれば有理数の集合に、表せなければ無理数の集合に入るので、和集合はすべての実数を含む。逆の包含は明らかである。

### Lean での証明

```lean
example : TextII.rationalReals ∪ TextII.irrationalReals = Set.univ := by
  apply Set.ext
  intro x
  simp only [TextII.irrationalReals, Set.mem_union, Set.mem_sdiff, Set.mem_univ]
  by_cases h : x ∈ TextII.rationalReals
  simp [h]
  simp [h]
```

</details>

## 第38問　無理数は非可算

任意演習です。一般の可算和では選択原理が関係しますが、今回は二つの可算集合の和だけを使います。

```lean
example : ¬ TextII.irrationalReals.Countable := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
有理数は可算である。無理数も可算だと仮定すれば、この二集合の和も可算になる。和集合は実数全体に一致するので、実数の非可算性と矛盾する。

### Lean での証明

```lean
example : ¬ TextII.irrationalReals.Countable := by
  intro h
  have hu := Set.Countable.union TextII.rationalRealsCountable h
  rw [TextII.rationalIrrationalUnion] at hu
  exact TextII.realsNotCountable (Set.countable_univ_iff.mp hu)
```

</details>

## 第39問　1の位置を部分集合にする

二値列で `true` になる位置を集めれば自然数の部分集合です。逆に各番号が集合に入るかどうかを並べれば列が復元できます。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。

```lean
example (s : TextII.BitSeq) (n : ℕ) : n ∈ TextII.bitsToSet s ↔ s n = true := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二値列から `true` の位置だけを記録すれば、自然数の部分集合ができます。記録されなかった位置の値は `false` と分かります。

### Lean での証明

```lean
example (s : TextII.BitSeq) (n : ℕ) : n ∈ TextII.bitsToSet s ↔ s n = true := by
  rfl
```

</details>

## 第40問　列を集合に変換して復元する

二値列で `true` になる位置を集めれば自然数の部分集合です。逆に各番号が集合に入るかどうかを並べれば列が復元できます。

ここで示すのは `TextII.setToBits (TextII.bitsToSet s) = s` です。

```lean
example (s : TextII.BitSeq) : TextII.setToBits (TextII.bitsToSet s) = s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`true` の位置を集めた集合に n が入るかどうかを調べると、元の第 n 成分が復元されます。各成分が戻るため列全体が元通りです。

### Lean での証明

```lean
example (s : TextII.BitSeq) : TextII.setToBits (TextII.bitsToSet s) = s := by
  funext n
  cases h : s n <;> simp [TextII.setToBits, TextII.bitsToSet, h]
```

</details>

## 第41問　集合を列に変換して復元する

二値列で `true` になる位置を集めれば自然数の部分集合です。逆に各番号が集合に入るかどうかを並べれば列が復元できます。

任意の元を一つ選び、左右の集合への所属が同じ条件になるかを調べましょう。

```lean
example (S : Set ℕ) : TextII.bitsToSet (TextII.setToBits S) = S := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
集合への所属を二値で記録し、`true` の位置を集め直すと、各 n の所属条件が元に戻ります。外延性から二つの集合は等しくなります。

### Lean での証明

```lean
example (S : Set ℕ) : TextII.bitsToSet (TextII.setToBits S) = S := by
  apply Set.ext
  intro n
  simp [TextII.bitsToSet, TextII.setToBits]
```

</details>

## 第42問　0–1無限列と冪集合の濃度は等しい

二値列で `true` になる位置を集めれば自然数の部分集合です。逆に各番号が集合に入るかどうかを並べれば列が復元できます。

ここで示すのは `TextII.SameSize TextII.BitSeq (Set ℕ)` です。

```lean
example : TextII.SameSize TextII.BitSeq (Set ℕ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
列と集合の変換は、どちらから始めても元に戻ります。したがって二値無限列の全体と自然数の冪集合は等濃です。

### Lean での証明

```lean
example : TextII.SameSize TextII.BitSeq (Set ℕ) := by
  exact ⟨TextII.bitsSetEquiv⟩
```

</details>

## 第43問　対角線論法を集合の言葉で表す

二値列で `true` になる位置を集めれば自然数の部分集合です。逆に各番号が集合に入るかどうかを並べれば列が復元できます。

式を整理して `(!f n n) = true ↔ ¬f n n = true` という形で考えてみましょう。

```lean
example (f : ℕ → TextII.BitSeq) : TextII.bitsToSet (TextII.diagonal f) = {n | n ∉ TextII.bitsToSet (f n)} := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第 n 列の第 n 成分を反転する操作は、第 n 集合に n が入らないときだけ n を選ぶ操作に対応します。これが集合で書いた対角線です。

### Lean での証明

```lean
example (f : ℕ → TextII.BitSeq) : TextII.bitsToSet (TextII.diagonal f) = {n | n ∉ TextII.bitsToSet (f n)} := by
  apply Set.ext
  intro n
  change (!(f n n)) = true ↔ ¬ f n n = true
  cases f n n <;> decide
```

</details>

## 第44問　総仕上げ：自然数の冪集合は非可算

二値列で `true` になる位置を集めれば自然数の部分集合です。逆に各番号が集合に入るかどうかを並べれば列が復元できます。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。

```lean
example : ¬ Countable (Set ℕ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
自然数の部分集合をすべて列挙できるなら、対応する二値無限列もすべて列挙できてしまいます。対角線論法の結論に反するので冪集合は非可算です。

### Lean での証明

```lean
example : ¬ Countable (Set ℕ) := by
  exact TextII.notCountableOfInj TextII.bitsSetEquiv TextII.bitsSetEquiv.injective TextII.bitSeqNotCountable
```

</details>
