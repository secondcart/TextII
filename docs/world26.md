# 第26回　整数・有理数・実数の構成

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全66問。代表元の取り替えを検証し、Cauchy 列と切断で実数を考えることが目標です。各問の解答は必要なときだけ開いてください。

[通常の Lean で試す補充教材](../Test/World26Supplement.lean)

## 第1問　形式的な差の同値性

組 (a,b) は形式的な差 a−b を表します。自然数の引き算では負の値を表せないので、`rw [TextII.intRel_iff]` で交差和の等式に直します。仮定 h なら末尾に `at h` を付けます。

ここで示すのは `TextII.intRel (3, 1) (5, 3)` です。

```lean
example : TextII.intRel (3, 1) (5, 3) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
(3, 1) と (5, 3) はどちらも差 2 を表します。交差和を比べても 3 + 3 = 1 + 5 となり、自然数の足し算だけで同じ整数だと確かめられます。

### Lean での証明

```lean
example : TextII.intRel (3, 1) (5, 3) := by
  rw [TextII.intRel_iff]
  norm_num
```

</details>

## 第2問　整数の関係：反射性

組 (a,b) は形式的な差 a−b を表します。自然数の引き算では負の値を表せないので、`rw [TextII.intRel_iff]` で交差和の等式に直します。仮定 h なら末尾に `at h` を付けます。

ここで示すのは `TextII.intRel p p` です。

```lean
example (p : TextII.IntPair) : TextII.intRel p p := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
同じ組を両側に置くと、交差和の条件は二成分を足す順序を交換した等式です。自然数の加法の交換法則が反射性を与えます。

### Lean での証明

```lean
example (p : TextII.IntPair) : TextII.intRel p p := by
  rw [TextII.intRel_iff]
  exact Nat.add_comm p.1 p.2
```

</details>

## 第3問　整数の関係：対称性

組 (a,b) は形式的な差 a−b を表します。自然数の引き算では負の値を表せないので、`rw [TextII.intRel_iff]` で交差和の等式に直します。仮定 h なら末尾に `at h` を付けます。

ここで示すのは `TextII.intRel q p` です。

```lean
example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel q p := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
組 (a,b) と (c,d) の同値性は a+d = b+c と書ける。この等式を逆向きに読み、和の順を入れ替えれば c+b = d+a となる。これは二つの組を逆にしたときの同値性である。

### Lean での証明

```lean
example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel q p := by
  rw [TextII.intRel_iff] at h
  rw [TextII.intRel_iff]
  omega
```

</details>

## 第4問　整数の関係：推移性

組 (a,b) は形式的な差 a−b を表します。自然数の引き算では負の値を表せないので、`rw [TextII.intRel_iff]` で交差和の等式に直します。仮定 h なら末尾に `at h` を付けます。

中間の代表元の成分を消去することで推移性を示します。整数の引き算はまだ使いません。

```lean
example (p q r : TextII.IntPair) (hpq : TextII.intRel p q) (hqr : TextII.intRel q r) : TextII.intRel p r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
三つの組を (a,b), (c,d), (e,f) とする。a+d = b+c と c+f = d+e を足し、両辺の共通項 c+d を消去すれば a+f = b+e が残る。したがって最初と最後の組も同値である。

### Lean での証明

```lean
example (p q r : TextII.IntPair) (hpq : TextII.intRel p q) (hqr : TextII.intRel q r) : TextII.intRel p r := by
  rw [TextII.intRel_iff] at hpq
  rw [TextII.intRel_iff] at hqr
  rw [TextII.intRel_iff]
  omega
```

</details>

## 第5問　同値関係から商型の等号

`intSetoid` は反射性・対称性・推移性をまとめ、`MyInt` はその `Quotient` です。`mkInt` は代表元から同値類を作ります。

```lean
example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.mkInt p = TextII.mkInt q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二組が同じ形式的な差を表せば、商の中では同じ整数です。代表元の同値性が商型の等号を証明する根拠になります。

### Lean での証明

```lean
example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.mkInt p = TextII.mkInt q := by
  exact Quotient.sound h
```

</details>

## 第6問　商型の等号から同値関係

組 (a,b) は形式的な差 a−b を表します。自然数の引き算では負の値を表せないので、`rw [TextII.intRel_iff]` で交差和の等式に直します。仮定 h なら末尾に `at h` を付けます。

ここで示すのは `TextII.intRel p q` です。

```lean
example (p q : TextII.IntPair) (h : TextII.mkInt p = TextII.mkInt q) : TextII.intRel p q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
商型で二つの整数が等しければ、もとの二組は同値です。これで整数の等号から自然数の交差和の等式に戻れます。

### Lean での証明

```lean
example (p q : TextII.IntPair) (h : TextII.mkInt p = TextII.mkInt q) : TextII.intRel p q := by
  exact Quotient.exact h
```

</details>

## 第7問　整数2の二つの表現

一つの整数を表す組は何通りもあります。組を取り替えても同じ結果になることを交差和で確かめてから、商型の等号に移ります。

代表元の同値性に帰着します。

```lean
example : TextII.mkInt (3, 1) = TextII.mkInt (5, 3) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
3−1 と 5−3 はともに 2 を表す。定義に戻ると、第一の左成分と第二の右成分の和は 3+3、残る二成分の和は 1+5 で等しい。よって商型で同じ元となる。

### Lean での証明

```lean
example : TextII.mkInt (3, 1) = TextII.mkInt (5, 3) := by
  apply TextII.intMkEqOfRel
  exact TextII.intPairExample
```

</details>

## 第8問　整数−3の二つの表現

一つの整数を表す組は何通りもあります。組を取り替えても同じ結果になることを交差和で確かめてから、商型の等号に移ります。

ここで示すのは `TextII.mkInt (0, 3) = TextII.mkInt (2, 5)` です。

```lean
example : TextII.mkInt (0, 3) = TextII.mkInt (2, 5) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
0−3 と 2−5 はともに −3 を表す。自然数の差を計算する代わりに、交差和 0+5 と 3+2 が等しいことを確かめれば、二つの組の同値性、したがって商型の等号が得られる。

### Lean での証明

```lean
example : TextII.mkInt (0, 3) = TextII.mkInt (2, 5) := by
  apply TextII.intMkEqOfRel
  rw [TextII.intRel_iff]
  norm_num
```

</details>

## 第9問　整数加法は代表元によらない

一つの整数を表す組は何通りもあります。組を取り替えても同じ結果になることを交差和で確かめてから、商型の等号に移ります。

式を整理して `p.1 + q.1 + (p'.2 + q'.2) = p.2 + q.2 + (p'.1 + q'.1)` という形で考えてみましょう。

```lean
example (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intAddPair p q) (TextII.intAddPair p' q') := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
足す二組をそれぞれ同値な組に替えても、二つの交差和の等式を足せば結果の同値性が得られます。したがって和は代表元の選び方に依存しません。

### Lean での証明

```lean
example (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intAddPair p q) (TextII.intAddPair p' q') := by
  rw [TextII.intRel_iff] at hp
  rw [TextII.intRel_iff] at hq
  simp only [TextII.intRel_iff, TextII.intAddPair]
  omega
```

</details>

## 第10問　商型上の加法の計算

`intAdd` は `Quotient.liftOn₂` を使い、`intAddRespect` を根拠に加法を定義しています。代表元での計算規則を確かめます。

```lean
example : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (7, 2) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
商での整数の和は、二組の第一成分同士と第二成分同士を足してから同値類を取ることで計算できます。

### Lean での証明

```lean
example : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (7, 2) := by
  rfl
```

</details>

## 第11問　加法の結果を整数5として表す

一つの整数を表す組は何通りもあります。組を取り替えても同じ結果になることを交差和で確かめてから、商型の等号に移ります。

式を整理して `TextII.mkInt (7, 2) = TextII.mkInt (5, 0)` という形で考えてみましょう。

```lean
example : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (5, 0) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
成分ごとに足すと (7, 2) になります。7 + 0 = 2 + 5 なので (5, 0) と同じ類です。結果を標準的な組に直さずに等号を示せます。

### Lean での証明

```lean
example : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (5, 0) := by
  rw [TextII.intAddMk]
  apply TextII.intMkEqOfRel
  rw [TextII.intRel_iff]
  norm_num
```

</details>

## 第12問　第一代表元の取り替え

積を一から書き下さずに済むよう、`TextII.intMul_balance` に分配法則の計算をまとめました。`rw [TextII.intRel_iff] at h` で用意した等式が、書き換えた目標のどこに現れるかを見てください。

```lean
example (p p' q : TextII.IntPair) (h : TextII.intRel p p') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
p と p′ が同値なら二つの交差和は等しい。それらを A, B と書き、q = (c,d) とする。積どうしの同値条件は展開してまとめると Ac+Bd = Bc+Ad となる。A = B より両辺は一致する。

### Lean での証明

```lean
example (p p' q : TextII.IntPair) (h : TextII.intRel p p') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q) := by
  rw [TextII.intRel_iff] at h
  rw [TextII.intMul_balance]
  rw [h]
```

</details>

## 第13問　代表元の乗法は可換

(a−b)(c−d) の正の項を第一成分に、負の項の大きさを第二成分に集めます。積を展開して交差和でまとめた補題 `TextII.intMul_balance` が使えます。

順序対の各成分を比較します。

```lean
example (p q : TextII.IntPair) : TextII.intMulPair p q = TextII.intMulPair q p := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
形式的な差の積では、同符号の積を第一成分に、異符号の積を第二成分に集めます。因子の順序を交換しても両成分の値は変わりません。

### Lean での証明

```lean
example (p q : TextII.IntPair) : TextII.intMulPair p q = TextII.intMulPair q p := by
  apply Prod.ext
  simp only [TextII.intMulPair]
  ring
  simp only [TextII.intMulPair]
  ring
```

</details>

## 第14問　両方の代表元を取り替える

(a−b)(c−d) の正の項を第一成分に、負の項の大きさを第二成分に集めます。積を展開して交差和でまとめた補題 `TextII.intMul_balance` が使えます。

中間に第一代表元だけを変えた組を置きます。

```lean
example (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q') := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
まず第一の代表元だけを取り替えても積は同値である。次に乗法の可換性を用いて第二の代表元を先頭に移し、同じ結果を適用する。元の順に戻し、二つの同値性を推移性でつなげばよい。

### Lean での証明

```lean
example (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q') := by
  apply TextII.intRelTrans _ (TextII.intMulPair p' q) _
  exact TextII.intMulLeft p p' q hp
  rw [TextII.intMulPairComm p' q, TextII.intMulPairComm p' q']
  exact TextII.intMulLeft q q' p' hq
```

</details>

## 第15問　商型上の乗法の計算

(a−b)(c−d) の正の項を第一成分に、負の項の大きさを第二成分に集めます。積を展開して交差和でまとめた補題 `TextII.intMul_balance` が使えます。

等号の両辺を定義どおりに計算して、どの段階で同じ式になるか確認しましょう。

```lean
example : TextII.intMul (TextII.mkInt (3, 1)) (TextII.mkInt (0, 3)) = TextII.mkInt (3, 9) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
商上の乗法は、差の積を展開して作った代表元の類を返します。入力を組で与えれば、その組の自然数の演算で積を計算できます。

### Lean での証明

```lean
example : TextII.intMul (TextII.mkInt (3, 1)) (TextII.mkInt (0, 3)) = TextII.mkInt (3, 9) := by
  rfl
```

</details>

## 第16問　符号の反転も代表元によらない

(a−b)(c−d) の正の項を第一成分に、負の項の大きさを第二成分に集めます。積を展開して交差和でまとめた補題 `TextII.intMul_balance` が使えます。

ここで示すのは `TextII.intRel (p.2, p.1) (q.2, q.1)` です。

```lean
example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel (p.2, p.1) (q.2, q.1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二成分を入れ替えると交差和の等式の左右も入れ替わります。もとの等式を逆向きに読めるため、符号の反転は代表元に依存しません。

### Lean での証明

```lean
example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel (p.2, p.1) (q.2, q.1) := by
  rw [TextII.intRel_iff] at h
  rw [TextII.intRel_iff]
  exact h.symm
```

</details>

## 第17問　整数の符号を反転する

差 a−b の符号を反転すると b−a です。この操作が代表元のどの成分を動かすか考えましょう。

```lean
example : TextII.intNeg (TextII.mkInt (3, 1)) = TextII.mkInt (1, 3) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
整数の符号反転は代表元の二成分を交換して定義される。(3,1) にこの操作を施すと (1,3) になるので、商型では 2 が −2 に移る。

### Lean での証明

```lean
example : TextII.intNeg (TextII.mkInt (3, 1)) = TextII.mkInt (1, 3) := by
  rfl
```

</details>

## 第18問　分母の非零条件

分母は 0 でないという証明を持たせます。`rw [TextII.ratRel_iff]` で分数の同値性を交差積の等式に直し、非零条件をどこで使うかに注目しましょう。

ここで示すのは `↑p.2 ≠ 0` です。

```lean
example (p : TextII.RatPair) : p.2.val ≠ 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
分母は整数の値と 0 でないことの証明を持つ部分型です。交差積を消去するとき、分母の非零性を改めて仮定する必要はありません。

### Lean での証明

```lean
example (p : TextII.RatPair) : p.2.val ≠ 0 := by
  exact p.2.property
```

</details>

## 第19問　有理数の関係：反射性

分母は 0 でないという証明を持たせます。`rw [TextII.ratRel_iff]` で分数の同値性を交差積の等式に直し、非零条件をどこで使うかに注目しましょう。

ここで示すのは `TextII.ratRel p p` です。

```lean
example (p : TextII.RatPair) : TextII.ratRel p p := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
同じ分数を二度使うと交差積の条件は、分子と分母を掛ける順序を交換した等式です。整数の乗法の交換法則から反射性が得られます。

### Lean での証明

```lean
example (p : TextII.RatPair) : TextII.ratRel p p := by
  rw [TextII.ratRel_iff]
  ring
```

</details>

## 第20問　有理数の関係：対称性

`linear_combination` は等式の左辺と右辺の差を指定した係数倍して足す操作です。ここでは仮定の差の符号を反転します。

```lean
example (p q : TextII.RatPair) (h : TextII.ratRel p q) : TextII.ratRel q p := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
分数を入れ替えても比較する二つの交差積は同じです。等式の向きと積の順序を整えれば対称性が従います。

### Lean での証明

```lean
example (p q : TextII.RatPair) (h : TextII.ratRel p q) : TextII.ratRel q p := by
  rw [TextII.ratRel_iff] at h
  rw [TextII.ratRel_iff]
  linear_combination -h
```

</details>

## 第21問　有理数の関係：非零分母による消去

分母は 0 でないという証明を持たせます。`rw [TextII.ratRel_iff]` で分数の同値性を交差積の等式に直し、非零条件をどこで使うかに注目しましょう。

ここで示すのは `TextII.ratRel p r` です。

```lean
example (p q r : TextII.RatPair) (hp : TextII.ratRel p q) (hq : TextII.ratRel q r) : TextII.ratRel p r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの交差積の等式に両端の分母を掛けてつなぐと、中間の分母が共通因子になります。これを消せるのは、その分母が 0 でないからです。

### Lean での証明

```lean
example (p q r : TextII.RatPair) (hp : TextII.ratRel p q) (hq : TextII.ratRel q r) : TextII.ratRel p r := by
  rw [TextII.ratRel_iff] at hp
  rw [TextII.ratRel_iff] at hq
  rw [TextII.ratRel_iff]
  apply mul_right_cancel₀ q.2.property
  linear_combination r.2.val * hp + p.2.val * hq
```

</details>

## 第22問　1/2と2/4の一致

分母は 0 でないという証明を持たせます。`rw [TextII.ratRel_iff]` で分数の同値性を交差積の等式に直し、非零条件をどこで使うかに注目しましょう。

`ratSetoid` は非零分母に制限した同値関係をまとめます。`MyRat` はその商型です。

```lean
example : TextII.mkRat (TextII.frac 1 2 (by norm_num)) = TextII.mkRat (TextII.frac 2 4 (by norm_num)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
分母 2 と 4 はどちらも 0 ではない。分数の同値条件は、分子と相手の分母を掛けた二つの積が等しいことである。1×4 = 2×2 なので商型では二つの分数が一致する。

### Lean での証明

```lean
example : TextII.mkRat (TextII.frac 1 2 (by norm_num)) = TextII.mkRat (TextII.frac 2 4 (by norm_num)) := by
  apply Quotient.sound
  change (1 : ℤ) * 4 = 2 * 2
  norm_num
```

</details>

## 第23問　分母が 0 の組を介する関係 (1, 1) から (0, 0) へ

分母の制限を取り払って、組 (0,0) を間に置きます。両端を直接比較したときと、この組を介して比較したときの違いを調べます。

式を整理して `1 * 0 = 1 * 0` という形で考えてみましょう。

```lean
example : TextII.rawRatRel (1, 1) (0, 0) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
分母 0 を許してしまうと、(1, 1) と (0, 0) の交差積は両側とも 0 です。交差積だけではこの異常な組を排除できません。

### Lean での証明

```lean
example : TextII.rawRatRel (1, 1) (0, 0) := by
  change (1 : ℤ) * 0 = 1 * 0
  norm_num
```

</details>

## 第24問　分母が 0 の組を介する関係 (0, 0) から (2, 1) へ

分母の制限を取り払って、組 (0,0) を間に置きます。両端を直接比較したときと、この組を介して比較したときの違いを調べます。

式を整理して `0 * 1 = 0 * 2` という形で考えてみましょう。

```lean
example : TextII.rawRatRel (0, 0) (2, 1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
(0, 0) と (2, 1) でも交差積はともに 0 です。これで 1 と 2 を表す異なる分数が同じ中間の組を介して結ばれてしまいます。

### Lean での証明

```lean
example : TextII.rawRatRel (0, 0) (2, 1) := by
  change (0 : ℤ) * 1 = 0 * 2
  norm_num
```

</details>

## 第25問　分母零を許すと推移性が壊れる

分母の制限を取り払って、組 (0,0) を間に置きます。両端を直接比較したときと、この組を介して比較したときの違いを調べます。

途中で `TextII.rawRatRel (1, 1) (2, 1)` が分かると、どの条件に使えるでしょうか。

```lean
example : ¬ TextII.RelTrans TextII.rawRatRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
(1,1) と (0,0)、(0,0) と (2,1) はいずれも交差積が両側とも 0 で等しい。ところが両端の組では 1×1 と 1×2 が異なる。したがって分母に 0 を許した関係は推移的でない。

### Lean での証明

```lean
example : ¬ TextII.RelTrans TextII.rawRatRel := by
  intro h
  have he := h (1, 1) (0, 0) (2, 1) TextII.rawRatFirst TextII.rawRatSecond
  change (1 : ℤ) * 1 = 1 * 2 at he
  norm_num at he
```

</details>

## 第26問　発展：有理数の加法と第一代表元

分数の演算を商型で定めるには、代表元を別の同値な組に替えても結果が同値になる必要があります。`TextII.ratRel_iff` を使い、片方ずつ替えます。

仮定の交差積を展開します。

```lean
example (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一つ目の分数を同値な表現に替えた二つの和を通分すると、もとの交差積の等式が使えます。固定した二つ目の分数は両辺に同じ寄与をします。

### Lean での証明

```lean
example (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q) := by
  rw [TextII.ratRel_iff] at hp
  simp only [TextII.ratRel_iff, TextII.ratAddPair]
  linear_combination (q.2.val ^ 2) * hp
```

</details>

## 第27問　発展：有理数の加法と第二代表元

分数の演算を商型で定めるには、代表元を別の同値な組に替えても結果が同値になる必要があります。`TextII.ratRel_iff` を使い、片方ずつ替えます。

第二代表元の仮定を展開します。

```lean
example (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p q') := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
一つ目を固定し、二つ目の分数だけを同値な組に替えても、和の交差積の等式は保たれます。これで両方の位置の取り替えがそろいました。

### Lean での証明

```lean
example (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p q') := by
  rw [TextII.ratRel_iff] at hq
  simp only [TextII.ratRel_iff, TextII.ratAddPair]
  linear_combination (p.2.val ^ 2) * hq
```

</details>

## 第28問　有理数の加法は代表元によらない

分数の演算を商型で定めるには、代表元を別の同値な組に替えても結果が同値になる必要があります。`TextII.ratRel_iff` を使い、片方ずつ替えます。

中間の代表元を指定します。

```lean
example (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q') := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
まず第一の代表元だけを替えた和を中間に置き、次に第二の代表元を替えます。同値関係の推移性から両方を替えた和も元の和と同値です。

### Lean での証明

```lean
example (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q') := by
  apply TextII.ratRelTrans _ (TextII.ratAddPair p' q) _
  exact TextII.ratAddLeft p p' q hp
  exact TextII.ratAddRight p' q q' hq
```

</details>

## 第29問　発展：有理数の乗法と第一代表元

分数の演算を商型で定めるには、代表元を別の同値な組に替えても結果が同値になる必要があります。`TextII.ratRel_iff` を使い、片方ずつ替えます。

式を整理して `p.1 * q.1 * (↑p'.2 * ↑q.2) = ↑p.2 * ↑q.2 * (p'.1 * q.1)` という形で考えてみましょう。

```lean
example (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
積の代表元は分子同士、分母同士を掛けて作ります。第一の分数の交差積の等式に同じ因子を掛ければ、積も同値になります。

### Lean での証明

```lean
example (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q) := by
  rw [TextII.ratRel_iff] at hp
  simp only [TextII.ratRel_iff, TextII.ratMulPair]
  linear_combination (q.1 * q.2.val) * hp
```

</details>

## 第30問　発展：有理数の乗法と第二代表元

分数の演算を商型で定めるには、代表元を別の同値な組に替えても結果が同値になる必要があります。`TextII.ratRel_iff` を使い、片方ずつ替えます。

式を整理して `p.1 * q.1 * (↑p.2 * ↑q'.2) = ↑p.2 * ↑q.2 * (p.1 * q'.1)` という形で考えてみましょう。

```lean
example (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p q') := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第二の分数の表し方を変えても、積の交差積には第一の分数から同じ因子が現れます。第二の分数の同値性がそのまま使えます。

### Lean での証明

```lean
example (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p q') := by
  rw [TextII.ratRel_iff] at hq
  simp only [TextII.ratRel_iff, TextII.ratMulPair]
  linear_combination (p.1 * p.2.val) * hq
```

</details>

## 第31問　有理数の乗法は代表元によらない

二つの分数を掛けるとき、第一の分数だけを取り替えた中間の積を経由します。そこで同値性の推移性を使います。

```lean
example (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q') := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第一の代表元だけを取り替えて得た積は元の積と同値である。その積の第二の代表元を取り替えても同値である。二つの結果を推移性で結べば、両方を取り替えた積も元の積と同値である。

### Lean での証明

```lean
example (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q') := by
  apply TextII.ratRelTrans _ (TextII.ratMulPair p' q) _
  exact TextII.ratMulLeft p p' q hp
  exact TextII.ratMulRight p' q q' hq
```

</details>

## 第32問　商型上の有理数：1/2+1/2

分数の演算を商型で定めるには、代表元を別の同値な組に替えても結果が同値になる必要があります。`TextII.ratRel_iff` を使い、片方ずつ替えます。

代表元の計算を同値関係に帰着します。

```lean
example : TextII.ratAdd (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 1 2 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
通分の規則で 1/2 と 1/2 を足すと 4/4 です。1/1 との交差積は一致するので、商型ではどちらも同じ 1 を表します。

### Lean での証明

```lean
example : TextII.ratAdd (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 1 2 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  apply Quotient.sound
  change (4 : ℤ) * 1 = 4 * 1
  norm_num
```

</details>

## 第33問　商型上の有理数：1/2×2/1

分数の演算を商型で定めるには、代表元を別の同値な組に替えても結果が同値になる必要があります。`TextII.ratRel_iff` を使い、片方ずつ替えます。

代表元の同値関係に帰着します。

```lean
example : TextII.ratMul (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 2 1 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1/2 と 2/1 を掛けると 2/2 になります。交差積で 1/1 と同値だと確かめれば、商の中で積が 1 に等しいと分かります。

### Lean での証明

```lean
example : TextII.ratMul (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 2 1 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  apply Quotient.sound
  change (2 : ℤ) * 1 = 2 * 1
  norm_num
```

</details>

## 第34問　定数列はCauchy列

Cauchy 列では、十分先の任意の二項の距離をいくらでも小さくできます。二列の同値性では、同じ番号の二項を比較します。二つの誤差を足すときは先に許容幅を分けておきます。

式を整理して `0 < ε` という形で考えてみましょう。

```lean
example (a : ℚ) : TextII.RatCauchy (fun _ => a) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
定数列ではどの二項を取っても差が 0 です。どの正の誤差に対しても最初から条件を満たすため、定数列は Cauchy 列です。

### Lean での証明

```lean
example (a : ℚ) : TextII.RatCauchy (fun _ => a) := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro m n hm hn
  simp only [sub_self, abs_zero]
  exact hε
```

</details>

## 第35問　Cauchy列の関係：反射性

同じ列を左右に置くと各項の差は必ず 0 です。どの正の誤差に対しても、最初の番号を共通して使えます。

```lean
example (q : TextII.CauchySeq) : TextII.seqRel q q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の正の誤差に対して、初めの番号を 0 とする。どの番号でも同じ項を引いた差の絶対値は 0 で、指定された誤差より小さい。よって列は自分自身と同値である。

### Lean での証明

```lean
example (q : TextII.CauchySeq) : TextII.seqRel q q := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro n hn
  simp only [sub_self, abs_zero]
  exact hε
```

</details>

## 第36問　Cauchy列の関係：対称性

Cauchy 列では、十分先の任意の二項の距離をいくらでも小さくできます。二列の同値性では、同じ番号の二項を比較します。二つの誤差を足すときは先に許容幅を分けておきます。

ここで示すのは `TextII.seqRel r q` です。

```lean
example (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.seqRel r q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二列の順序を逆にしても差の絶対値は変わりません。したがって同じ誤差に対して、もとの添字の境界をそのまま使えます。

### Lean での証明

```lean
example (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.seqRel r q := by
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  rw [abs_sub_comm (r.val n) (q.val n)]
  exact hN n hn
```

</details>

## 第37問　誤差を半分ずつに分ける

Cauchy 列では、十分先の任意の二項の距離をいくらでも小さくできます。二列の同値性では、同じ番号の二項を比較します。二つの誤差を足すときは先に許容幅を分けておきます。

途中で `|a - c| ≤ |a - b| + |b - c|` が分かると、どの条件に使えるでしょうか。

```lean
example (a b c ε : ℚ) (ha : |a - b| < ε / 2) (hb : |b - c| < ε / 2) : |a - c| < ε := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
a と c の距離は、b を経由する二つの距離の和以下です。各距離が ε/2 未満なら和は ε 未満なので、両端の距離も ε 未満になります。

### Lean での証明

```lean
example (a b c ε : ℚ) (ha : |a - b| < ε / 2) (hb : |b - c| < ε / 2) : |a - c| < ε := by
  have ht := abs_sub_le a b c
  linarith
```

</details>

## 第38問　Cauchy列の関係：推移性

Cauchy 列では、十分先の任意の二項の距離をいくらでも小さくできます。二列の同値性では、同じ番号の二項を比較します。二つの誤差を足すときは先に許容幅を分けておきます。

途中で `0 < ε / 2` が分かると、どの条件に使えるでしょうか。

```lean
example (q r s : TextII.CauchySeq) (hqr : TextII.seqRel q r) (hrs : TextII.seqRel r s) : TextII.seqRel q s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二組の列にそれぞれ誤差 ε/2 を指定し、二つの境界の大きいほうから先を見ます。両方の評価が同時に使え、三角不等式で推移性が従います。

### Lean での証明

```lean
example (q r s : TextII.CauchySeq) (hqr : TextII.seqRel q r) (hrs : TextII.seqRel r s) : TextII.seqRel q s := by
  intro ε hε
  have hh : 0 < ε / 2 := by linarith
  rcases hqr (ε / 2) hh with ⟨N₁, h₁⟩
  rcases hrs (ε / 2) hh with ⟨N₂, h₂⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have ha := h₁ n (le_trans (le_max_left N₁ N₂) hn)
  have hb := h₂ n (le_trans (le_max_right N₁ N₂) hn)
  exact TextII.halfErrorBound (q.val n) (r.val n) (s.val n) ε ha hb
```

</details>

## 第39問　Cauchy列の同値性から商型の等号

`seqSetoid` は列の同値関係をまとめた `Setoid` です。`MyReal` はその商型で、実数の順序や完備性をまだ実装していません。

```lean
example (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.mkReal q = TextII.mkReal r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
項ごとの差が 0 に近づく二列は、商を作る同値関係で結ばれます。各項が等しくなくても、その同値類は同じ実数です。

### Lean での証明

```lean
example (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.mkReal q = TextII.mkReal r := by
  exact Quotient.sound h
```

</details>

## 第40問　逆数は任意の正の誤差より小さくなる

数列の初めの数項が違っていても、同じ番号の項の差が 0 に近づけば、ここで作る商型では同じ実数を表します。

途中で `↑N ≤ ↑n` が分かると、どの条件に使えるでしょうか。

```lean
example (ε : ℚ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |TextII.recip n| < ε := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の誤差の逆数を超える自然数を選ぶと、それ以後の n について 1/(n + 1) は指定した誤差より小さくなります。

### Lean での証明

```lean
example (ε : ℚ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |TextII.recip n| < ε := by
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  have hc : (N : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hd : 0 < (n : ℚ) + 1 := by positivity
  have hpos : 0 ≤ TextII.recip n := by unfold TextII.recip; positivity
  rw [abs_of_nonneg hpos]
  unfold TextII.recip
  apply (div_lt_iff₀ hd).mpr
  have he := (div_lt_iff₀ hε).mp hN
  nlinarith [mul_nonneg hε.le (show 0 ≤ (n : ℚ) - (N : ℚ) by linarith)]
```

</details>

## 第41問　1に近づく列はCauchy列

数列の初めの数項が違っていても、同じ番号の項の差が 0 に近づけば、ここで作る商型では同じ実数を表します。

誤差を半分にして逆数の評価を得ます。

```lean
example : TextII.RatCauchy TextII.nearOne := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1 + 1/(n + 1) の二項を引くと定数項 1 が消えます。二つの逆数をともに ε/2 未満にすれば、差の絶対値を ε 未満に抑えられます。

### Lean での証明

```lean
example : TextII.RatCauchy TextII.nearOne := by
  intro ε hε
  rcases TextII.recipSmall (ε / 2) (by linarith) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro m n hm hn
  have ha := hN m hm
  have hb := hN n hn
  have he : TextII.nearOne m - TextII.nearOne n = TextII.recip m - TextII.recip n := by unfold TextII.nearOne; ring
  rw [he]
  have ht := abs_sub_le (TextII.recip m) 0 (TextII.recip n)
  rw [sub_zero, zero_sub, abs_neg] at ht
  linarith
```

</details>

## 第42問　定数列1と近似列は同値

数列の初めの数項が違っていても、同じ番号の項の差が 0 に近づけば、ここで作る商型では同じ実数を表します。

式を整理して `|1 - (1 + TextII.recip n)| < ε` という形で考えてみましょう。

```lean
example : TextII.seqRel (TextII.constSeq 1) TextII.nearOneSeq := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
定数列 1 との距離は 1/(n + 1) です。この値はいくらでも小さくなるので、定数列と近似列は同値です。

### Lean での証明

```lean
example : TextII.seqRel (TextII.constSeq 1) TextII.nearOneSeq := by
  intro ε hε
  rcases TextII.recipSmall ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  change |1 - (1 + TextII.recip n)| < ε
  have he : 1 - (1 + TextII.recip n) = -TextII.recip n := by ring
  rw [he, abs_neg]
  exact hN n hn
```

</details>

## 第43問　異なるCauchy列が同じ実数を表す

数列の初めの数項が違っていても、同じ番号の項の差が 0 に近づけば、ここで作る商型では同じ実数を表します。

同値関係から商型の等号を得ます。

```lean
example : TextII.mkReal (TextII.constSeq 1) = TextII.mkReal TextII.nearOneSeq := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どの有限の添字でも近似列の値は 1 より大きいままです。それでも差が 0 に近づくため、二列は商型で同じ実数を表します。

### Lean での証明

```lean
example : TextII.mkReal (TextII.constSeq 1) = TextII.mkReal TextII.nearOneSeq := by
  exact TextII.seqMkEq _ _ TextII.nearOneRel
```

</details>

## 第44問　異なる定数列は同値でない

数列の初めの数項が違っていても、同じ番号の項の差が 0 に近づけば、ここで作る商型では同じ実数を表します。

途中で `q - r ≠ 0` が分かると、どの条件に使えるでしょうか。

```lean
example (q r : ℚ) (hne : q ≠ r) : ¬ TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
q ≠ r なら距離 ｜q−r｜ は正である。これを許容誤差に取る。二つの定数列が同値なら十分先では距離がこの誤差より小さいはずだが、どの項でも距離は許容誤差そのものなので矛盾する。

### Lean での証明

```lean
example (q r : ℚ) (hne : q ≠ r) : ¬ TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := by
  intro h
  have hd : q - r ≠ 0 := sub_ne_zero.mpr hne
  have hp : 0 < |q - r| := abs_pos.mpr hd
  rcases h |q - r| hp with ⟨N, hN⟩
  have he := hN N (le_refl N)
  exact (lt_irrefl _) he
```

</details>

## 第45問　有理数の切断：非空

有理数 r より小さい数の集合を考えます。切断の四条件は、空でないこと、全体でないこと、下に閉じること、最大元を持たないことです。

式を整理して `r - 1 < r` という形で考えてみましょう。

```lean
example (r : ℚ) : (TextII.rationalCut r).Nonempty := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
r がどの有理数であっても r−1 はやはり有理数で、r より真に小さい。したがって r−1 はこの切断の元であり、空でないことが分かる。

### Lean での証明

```lean
example (r : ℚ) : (TextII.rationalCut r).Nonempty := by
  refine ⟨r - 1, ?_⟩
  change r - 1 < r
  linarith
```

</details>

## 第46問　有理数の切断：全体ではない

有理数 r より小さい数の集合を考えます。切断の四条件は、空でないこと、全体でないこと、下に閉じること、最大元を持たないことです。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。

```lean
example (r : ℚ) : ∃ x : ℚ, x ∉ TextII.rationalCut r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
r より小さい有理数を集めると、境界の r 自身は入りません。この一点が、切断が有理数全体でないことの証人です。

### Lean での証明

```lean
example (r : ℚ) : ∃ x : ℚ, x ∉ TextII.rationalCut r := by
  refine ⟨r, ?_⟩
  exact lt_irrefl r
```

</details>

## 第47問　有理数の切断：下方閉性

有理数 r より小さい数の集合を考えます。切断の四条件は、空でないこと、全体でないこと、下に閉じること、最大元を持たないことです。

二つの元と仮定を取ります。

```lean
example (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∀ y : ℚ, y < x → y ∈ TextII.rationalCut r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x < r かつ y < x なら y < r です。切断の中の点からさらに小さい有理数へ移っても、切断の中に残ります。

### Lean での証明

```lean
example (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∀ y : ℚ, y < x → y ∈ TextII.rationalCut r := by
  intro x hx y hy
  exact lt_trans hy hx
```

</details>

## 第48問　有理数の切断：さらに大きい元

有理数 r より小さい数の集合を考えます。切断の四条件は、空でないこと、全体でないこと、下に閉じること、最大元を持たないことです。

式を整理して `(x + r) / 2 < r` という形で考えてみましょう。

```lean
example (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∃ y ∈ TextII.rationalCut r, x < y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
x < r なら x と r の中点は有理数で、x より大きく r より小さい点です。どの元にもより大きな元があり、最大元は存在しません。

### Lean での証明

```lean
example (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∃ y ∈ TextII.rationalCut r, x < y := by
  intro x hx
  change x < r at hx
  refine ⟨(x + r) / 2, ?_, ?_⟩
  change (x + r) / 2 < r
  linarith
  linarith
```

</details>

## 第49問　四条件を組み合わせる

有理数 r より小さい数の集合を考えます。切断の四条件は、空でないこと、全体でないこと、下に閉じること、最大元を持たないことです。

ここで示すのは `TextII.IsCut (TextII.rationalCut r)` です。

```lean
example (r : ℚ) : TextII.IsCut (TextII.rationalCut r) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
r 未満の有理数の集合は r−1 を含むが r は含まない。より小さい元もやはり r 未満であり、任意の元と r の中点を取ればさらに大きい元が得られる。以上で切断の四条件がそろう。

### Lean での証明

```lean
example (r : ℚ) : TextII.IsCut (TextII.rationalCut r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exact TextII.rationalCutNonempty r
  exact TextII.rationalCutProper r
  exact TextII.rationalCutDownward r
  exact TextII.rationalCutLarger r
```

</details>

## 第50問　2未満の集合に最大元がない

有理数 r より小さい数の集合を考えます。切断の四条件は、空でないこと、全体でないこと、下に閉じること、最大元を持たないことです。

一般の有理数の切断の結果を使います。

```lean
example : ∀ x ∈ TextII.rationalCut 2, ∃ y ∈ TextII.rationalCut 2, x < y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
2 より小さい有理数 x を一つ取る。x と 2 の中点 (x+2)/2 も有理数であり、x より大きく 2 より小さい。どの候補もこのように更新できるから最大元はない。

### Lean での証明

```lean
example : ∀ x ∈ TextII.rationalCut 2, ∃ y ∈ TextII.rationalCut 2, x < y := by
  exact TextII.rationalCutLarger 2
```

</details>

## 第51問　閉じた下方集合は切断でない

有理数 r より小さい数の集合を考えます。切断の四条件は、空でないこと、全体でないこと、下に閉じること、最大元を持たないことです。

途中で `r ∈ {q | q ≤ r}` が分かると、どの条件に使えるでしょうか。

```lean
example (r : ℚ) : ¬ TextII.IsCut {q : ℚ | q ≤ r} := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
r 以下の有理数を集めると r 自身も集合に入る。切断であれば、r より大きく同じ集合に入る元が存在するはずである。しかし所属条件よりその元は r 以下となり、矛盾する。

### Lean での証明

```lean
example (r : ℚ) : ¬ TextII.IsCut {q : ℚ | q ≤ r} := by
  intro h
  have hr : r ∈ ({q : ℚ | q ≤ r} : Set ℚ) := le_refl r
  rcases h.2.2.2 r hr with ⟨y, hy, hlt⟩
  exact (not_lt_of_ge hy) hlt
```

</details>

## 第52問　平方根の切断：非空

平方根を有理数として仮定せず、非正の数と平方が 2 より小さい数を集めます。`TextII.mem_sqrtCut` で所属をこの二つの場合に分けられます。

式を整理して `0 ≤ 0 ∨ 0 ^ 2 < 2` という形で考えてみましょう。

```lean
example : TextII.sqrtCut.Nonempty := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
0 は非正なので、平方根の切断を定める二条件のうち第一の条件を満たす。したがって 0 が集合の元である。非空性にはこの一つの例で十分である。

### Lean での証明

```lean
example : TextII.sqrtCut.Nonempty := by
  refine ⟨0, ?_⟩
  rw [TextII.mem_sqrtCut]
  left
  exact le_refl 0
```

</details>

## 第53問　平方根の切断：真部分集合

平方根を有理数として仮定せず、非正の数と平方が 2 より小さい数を集めます。`TextII.mem_sqrtCut` で所属をこの二つの場合に分けられます。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。

```lean
example : ∃ x : ℚ, x ∉ TextII.sqrtCut := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2 は正であり、平方が 4 なので 2 未満という条件も満たしません。したがって平方根を表す切断には入らず、切断は有理数全体とは異なります。

### Lean での証明

```lean
example : ∃ x : ℚ, x ∉ TextII.sqrtCut := by
  refine ⟨2, ?_⟩
  rw [TextII.mem_sqrtCut]
  norm_num
```

</details>

## 第54問　平方根の切断は下に閉じている

平方根を有理数として仮定せず、非正の数と平方が 2 より小さい数を集めます。`TextII.mem_sqrtCut` で所属をこの二つの場合に分けられます。

式を整理して `y ≤ 0 ∨ y ^ 2 < 2` という形で考えてみましょう。

```lean
example : ∀ x ∈ TextII.sqrtCut, ∀ y : ℚ, y < x → y ∈ TextII.sqrtCut := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
切断の元 x より小さい y を取る。y が非正なら定義から入る。y が正なら 0 < y < x であり、x は正だから x² < 2 を満たす。よって y² < x² < 2 となり、やはり切断に入る。

### Lean での証明

```lean
example : ∀ x ∈ TextII.sqrtCut, ∀ y : ℚ, y < x → y ∈ TextII.sqrtCut := by
  intro x hx y hy
  rw [TextII.mem_sqrtCut] at hx
  rw [TextII.mem_sqrtCut]
  by_cases h : y ≤ 0
  exact Or.inl h
  right
  have hx0 : 0 < x := by linarith
  have hs := hx.resolve_left (not_le_of_gt hx0)
  nlinarith [mul_pos (show 0 < x - y by linarith) (show 0 < x + y by linarith)]
```

</details>

## 第55問　発展：更新式と元の差

`field_simp` は分母を払うタクティクです。非零分母を確認してから `ring` で整理します。

```lean
example (q : ℚ) (h : 0 < q) : TextII.sqrtStep q - q = (2 - q ^ 2) / (q + 2) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
更新後の値と q の差は (2 − q²)/(q + 2) です。q が正なら分母は正なので、更新する方向は q² と 2 の比較で決まります。

### Lean での証明

```lean
example (q : ℚ) (h : 0 < q) : TextII.sqrtStep q - q = (2 - q ^ 2) / (q + 2) := by
  have hd : q + 2 ≠ 0 := by linarith
  unfold TextII.sqrtStep
  field_simp [hd] <;> ring
```

</details>

## 第56問　発展：更新式の平方

平方と 2 の大小によって、有理数の候補を少しだけ動かします。移動の向きと、移動後も境界の同じ側にとどまることを別々に確認しましょう。

途中で `q + 2 ≠ 0` が分かると、どの条件に使えるでしょうか。

```lean
example (q : ℚ) (h : 0 < q) : (TextII.sqrtStep q) ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
更新後の平方と 2 の差は、更新前の q² − 2 に正の係数 2/(q + 2)² を掛けたものです。したがって更新の前後で差の符号は変わりません。

### Lean での証明

```lean
example (q : ℚ) (h : 0 < q) : (TextII.sqrtStep q) ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2 := by
  have hd : q + 2 ≠ 0 := by linarith
  unfold TextII.sqrtStep
  field_simp [hd] <;> ring
```

</details>

## 第57問　更新式は元より大きい

平方と 2 の大小によって、有理数の候補を少しだけ動かします。移動の向きと、移動後も境界の同じ側にとどまることを別々に確認しましょう。

途中で `TextII.sqrtStep q - q = (2 - q ^ 2) / (q + 2)` が分かると、どの条件に使えるでしょうか。

```lean
example (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : q < TextII.sqrtStep q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の q で q² < 2 なら、更新による増分の分子 2 − q² も分母 q + 2 も正です。よって更新後の有理数は元より大きくなります。

### Lean での証明

```lean
example (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : q < TextII.sqrtStep q := by
  have he := TextII.sqrtStepDiff q h
  have hp : 0 < (2 - q ^ 2) / (q + 2) := div_pos (by linarith) (by linarith)
  linarith
```

</details>

## 第58問　更新式の平方も2未満

平方と 2 の大小によって、有理数の候補を少しだけ動かします。移動の向きと、移動後も境界の同じ側にとどまることを別々に確認しましょう。

途中で `TextII.sqrtStep q ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2` が分かると、どの条件に使えるでしょうか。

```lean
example (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : (TextII.sqrtStep q) ^ 2 < 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
更新前に q² − 2 が負なら、正の係数を掛けた更新後の差も負です。値を大きくしても平方は 2 未満にとどまります。

### Lean での証明

```lean
example (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : (TextII.sqrtStep q) ^ 2 < 2 := by
  have he := TextII.sqrtStepSquare q h
  have hn : 2 * (q ^ 2 - 2) / (q + 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith
```

</details>

## 第59問　平方根の切断には最大元がない

平方と 2 の大小によって、有理数の候補を少しだけ動かします。移動の向きと、移動後も境界の同じ側にとどまることを別々に確認しましょう。

式を整理して `1 ≤ 0 ∨ 1 ^ 2 < 2` という形で考えてみましょう。

```lean
example : ∀ q ∈ TextII.sqrtCut, ∃ r ∈ TextII.sqrtCut, q < r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
非正の元には 1 を、正の元には更新式の値を選べます。どちらも切断内で元より大きいので、この切断に最大元はありません。

### Lean での証明

```lean
example : ∀ q ∈ TextII.sqrtCut, ∃ r ∈ TextII.sqrtCut, q < r := by
  intro q hq
  rw [TextII.mem_sqrtCut] at hq
  by_cases h : q ≤ 0
  refine ⟨1, ?_, ?_⟩
  rw [TextII.mem_sqrtCut]
  norm_num
  linarith
  have hp : 0 < q := lt_of_not_ge h
  have hs := hq.resolve_left h
  refine ⟨TextII.sqrtStep q, ?_, ?_⟩
  rw [TextII.mem_sqrtCut]
  exact Or.inr (TextII.sqrtStepBelow q hp hs)
  exact TextII.sqrtStepLarger q hp hs
```

</details>

## 第60問　平方根2に対応するDedekind切断

平方と 2 の大小によって、有理数の候補を少しだけ動かします。移動の向きと、移動後も境界の同じ側にとどまることを別々に確認しましょう。

ここで示すのは `TextII.IsCut TextII.sqrtCut` です。

```lean
example : TextII.IsCut TextII.sqrtCut := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
0 はこの集合に入り、2 は入らない。非正の数はすべて入り、正の範囲では平方の大小から下方閉性が従う。さらに先ほどの更新式で任意の元より大きい元を集合内に取れるから切断である。

### Lean での証明

```lean
example : TextII.IsCut TextII.sqrtCut := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exact TextII.sqrtCutNonempty
  exact TextII.sqrtCutProper
  exact TextII.sqrtCutDownward
  exact TextII.sqrtCutLarger
```

</details>

## 第61問　有理数の切断：上界の条件

平方と 2 の大小によって、有理数の候補を少しだけ動かします。移動の向きと、移動後も境界の同じ側にとどまることを別々に確認しましょう。

途中で `s < x` が分かると、どの条件に使えるでしょうか。

```lean
example (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : ∀ x ∈ TextII.sqrtCut, x ≤ s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の s で s² > 2 なら、s を超える数の平方も 2 を超えます。したがって切断に入る数はすべて s 以下で、s は上界です。

### Lean での証明

```lean
example (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : ∀ x ∈ TextII.sqrtCut, x ≤ s := by
  intro x hx
  rw [TextII.mem_sqrtCut] at hx
  rcases hx with h | h
  linarith
  by_contra hn
  have hlt : s < x := lt_of_not_ge hn
  nlinarith [mul_pos (show 0 < x - s by linarith) (show 0 < x + s by linarith)]
```

</details>

## 第62問　平方が2より大きいときの更新式

平方と 2 の大小によって、有理数の候補を少しだけ動かします。移動の向きと、移動後も境界の同じ側にとどまることを別々に確認しましょう。

途中で `0 < TextII.sqrtStep s` が分かると、どの条件に使えるでしょうか。

```lean
example (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : 0 < TextII.sqrtStep s ∧ TextII.sqrtStep s < s ∧ 2 < (TextII.sqrtStep s) ^ 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の上界候補 s の平方が 2 より大きいとき、更新による増分は負です。更新後も正で平方は 2 を超えるので、さらに小さい上界が得られます。

### Lean での証明

```lean
example (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : 0 < TextII.sqrtStep s ∧ TextII.sqrtStep s < s ∧ 2 < (TextII.sqrtStep s) ^ 2 := by
  have hp : 0 < TextII.sqrtStep s := by unfold TextII.sqrtStep; positivity
  have hd := TextII.sqrtStepDiff s hs
  have hn : (2 - s ^ 2) / (s + 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have he := TextII.sqrtStepSquare s hs
  have hpos : 0 < 2 * (s ^ 2 - 2) / (s + 2) ^ 2 := div_pos (by linarith) (by positivity)
  exact ⟨hp, by linarith, by linarith⟩
```

</details>

## 第63問　発展：有理数には上限が存在しない

平方が2の有理数はないという既習の結果は `hNoSquare` として明示します。実数の存在や平方根は使用しません。

```lean
example (hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2) : ¬ ∃ s : ℚ, IsLUB TextII.sqrtCut s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
上限候補は 1 以上です。平方が 2 未満なら切断内にさらに大きい元があり、2 を超えるならさらに小さい上界があります。等号も仮定で除かれるため、有理数の上限は存在しません。

### Lean での証明

```lean
example (hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2) : ¬ ∃ s : ℚ, IsLUB TextII.sqrtCut s := by
  intro h
  rcases h with ⟨s, hs⟩
  have h1 : (1 : ℚ) ∈ TextII.sqrtCut := by change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2; norm_num
  have hle : (1 : ℚ) ≤ s := hs.1 h1
  have hp : 0 < s := by linarith
  by_cases hlt : s ^ 2 < 2
  have hm : TextII.sqrtStep s ∈ TextII.sqrtCut := Or.inr (TextII.sqrtStepBelow s hp hlt)
  exact (not_lt_of_ge (hs.1 hm)) (TextII.sqrtStepLarger s hp hlt)
  have hgt : 2 < s ^ 2 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (hNoSquare s))
  rcases TextII.sqrtStepAbove s hp hgt with ⟨hp', hlt', hsq'⟩
  have hub : TextII.sqrtStep s ∈ upperBounds TextII.sqrtCut := TextII.sqrtCutUpper _ hp' hsq'
  exact (not_lt_of_ge (hs.2 hub)) hlt'
```

</details>

## 第64問　自然数から自作整数への単射

数の範囲を広げるとき、元の二つの値が一つに潰れないことを調べます。商型の等号を代表元の同値性まで戻して比べます。

途中で `TextII.intRel (n, 0) (m, 0)` が分かると、どの条件に使えるでしょうか。

```lean
example : Function.Injective TextII.natToMyInt := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
n を (n, 0) の類に送ります。二つの類が等しいなら交差和は n + 0 = 0 + m となり、もとの自然数が一致します。

### Lean での証明

```lean
example : Function.Injective TextII.natToMyInt := by
  intro n m h
  have hr := TextII.intRelOfMkEq (n, 0) (m, 0) h
  change n + 0 = 0 + m at hr
  omega
```

</details>

## 第65問　整数から自作有理数への単射

数の範囲を広げるとき、元の二つの値が一つに潰れないことを調べます。商型の等号を代表元の同値性まで戻して比べます。

二つの入力に対して出力が等しいと仮定します。出力のどの情報から元の入力を復元できるでしょうか。

```lean
example : Function.Injective TextII.intToMyRat := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
整数を分母 1 の分数に移すと、同じ有理数を表す条件は a × 1 = 1 × b になります。したがって元の整数は等しく、埋め込みは単射です。

### Lean での証明

```lean
example : Function.Injective TextII.intToMyRat := by
  intro a b h
  unfold TextII.intToMyRat at h
  have hr : TextII.ratRel (TextII.frac a 1 (by norm_num)) (TextII.frac b 1 (by norm_num)) := Quotient.exact h
  change a * 1 = 1 * b at hr
  simp only [mul_one, one_mul] at hr
  exact hr
```

</details>

## 第66問　有理数から自作実数への単射

数の範囲を広げるとき、元の二つの値が一つに潰れないことを調べます。商型の等号を代表元の同値性まで戻して比べます。

途中で `TextII.seqRel (TextII.constSeq q) (TextII.constSeq r)` が分かると、どの条件に使えるでしょうか。

```lean
example : Function.Injective TextII.ratToMyReal := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
異なる有理数を定数列にすると、項ごとの距離は一定の正数です。0 には近づかないので二列は異なる実数を表します。

### Lean での証明

```lean
example : Function.Injective TextII.ratToMyReal := by
  intro q r h
  by_contra hne
  have hr : TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := Quotient.exact h
  exact TextII.constNotRel q r hne hr
```

</details>
