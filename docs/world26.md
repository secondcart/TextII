# 第26回　整数・有理数・実数の構成

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

2 から 5 を引くには、数の範囲をどう広げればよいでしょうか。同じ数をいくつもの組や数列で表すとき、どの表示で計算しても答えが変わらない理由を全66問で調べます。

| 問題 | 数を表すもの | 同じ数かどうかの判定 |
| --- | --- | --- |
| 第1〜17問 | 自然数の組 | 差を表す二組の交差和が一致します。 |
| 第18〜33問 | 分母が 0 でない整数の組 | 分数の交差積が一致します。 |
| 第34〜44問 | 有理 Cauchy 列 | 同じ番号の項の差が 0 に近づきます。 |
| 第45〜63問 | Dedekind 切断 | 境界より小さい側に入る有理数が一致します。 |
| 第64〜66問 | もとの数を新しい型に送る写像 | 像が等しいときに入力も等しいことを確認します。 |

第8・25・44・63問には紙の課題があります。解答例は模範解答とは別に開けます。[補足教材](../Test/World26Supplement.lean) では、格子点や非零分母の計算、下から 1 に近づく数列、更新を繰り返した数列と切断の上界の一致も Lean で確認できます。

通常の Lean で以下の証明を試すときは、最初に次の二行を置きます。

```lean
import Game.Topics.NumberConstruction
open Set
```

## 第1問　形式的な差の同値性

組 (3, 1) と (5, 3) は、どのように比べれば同じ差を表すと分かるでしょうか。

自然数の組 (a, b) に「a から b を引いた数」という意味を持たせます。自然数の引き算は 0 で止まるので、(c, d) と比べるときは、足し算だけで書ける交差和 `a + d = b + c` を使います。

```lean
example : TextII.intRel (3, 1) (5, 3) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
交差和は 3 + 3 = 1 + 5 です。どちらの組も 2 を表します。この判定方法は第一成分のほうが小さい場合にも使えます。

### Lean での証明

```lean
example : TextII.intRel (3, 1) (5, 3) := by
  rw [TextII.intRel_iff]
  norm_num
```

</details>

## 第2問　整数の関係：反射性

第1問の交差和で、左右に同じ組を置くと何が変わりますか。

`TextII.IntPair` は自然数の組の型です。組 `p` の第一成分を `p.1`、第二成分を `p.2` と書きます。

```lean
example (p : TextII.IntPair) : TextII.intRel p p := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`p.1 + p.2 = p.2 + p.1` は加法の交換法則です。これで、どの組も自分自身と同値だと分かります。

### Lean での証明

```lean
example (p : TextII.IntPair) : TextII.intRel p p := by
  rw [TextII.intRel_iff]
  exact Nat.add_comm p.1 p.2
```

</details>

## 第3問　整数の関係：対称性

組を比べる順序を逆にしたとき、二つの交差和はどう入れ替わりますか。

仮定 `h` を書き換えるときは `rw [TextII.intRel_iff] at h` と書きます。`at h` を外すと目標のほうが変わります。

```lean
example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel q p := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
(a, b) と (c, d) が同値なら a + d = b + c です。等号の向きを逆にし、各辺で足す順番を替えると c + b = d + a です。これは (c, d) と (a, b) が同値であることを表します。

### Lean での証明

```lean
example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel q p := by
  rw [TextII.intRel_iff] at h
  rw [TextII.intRel_iff]
  omega
```

</details>

## 第4問　整数の関係：推移性

第3問では一つの等式を使いました。二つの等式から中間の組を消すには、両辺に何が共通していればよいでしょうか。

```lean
example (p q r : TextII.IntPair) (hpq : TextII.intRel p q) (hqr : TextII.intRel q r) : TextII.intRel p r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
(a, b)、(c, d)、(e, f) の間で a + d = b + c と c + f = d + e が成り立つとします。辺々を足し、両辺から c + d を消すと a + f = b + e です。したがって両端の組も同値です。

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

第2〜4問で同値関係ができました。組が違っていても、同じ整数を表すことを Lean でどう書きますか。

`TextII.MyInt` はこの関係で組をまとめた商型です。`TextII.mkInt p` は組 `p` の同値類で、`p` をこの類の代表元と呼びます。

```lean
example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.mkInt p = TextII.mkInt q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
同値な二つの組は一つの類に入ります。`p = q` を示さなくても、`TextII.mkInt p = TextII.mkInt q` が得られます。

### Lean での証明

```lean
example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.mkInt p = TextII.mkInt q := by
  exact Quotient.sound h
```

</details>

## 第6問　商型の等号から同値関係

第5問とは逆に、同じ整数を表すという情報から、もとの組の間にどんな関係を取り戻せますか。

```lean
example (p q : TextII.IntPair) (h : TextII.mkInt p = TextII.mkInt q) : TextII.intRel p q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
同値類が等しいなら、その代表元は同値です。第5問と合わせると、整数の等号と交差和の等式を両方向に読み替えられます。

### Lean での証明

```lean
example (p q : TextII.IntPair) (h : TextII.mkInt p = TextII.mkInt q) : TextII.intRel p q := by
  exact Quotient.exact h
```

</details>

## 第7問　整数 2 の二つの表現

第1問で比べた二つの組を、今度は `TextII.mkInt` で整数に移します。第1問の計算結果をどこで使えますか。

```lean
example : TextII.mkInt (3, 1) = TextII.mkInt (5, 3) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第1問で (3, 1) と (5, 3) の交差和が等しいことを確かめました。第5問より同値な代表元の類は等しいので、両方が同じ整数 2 を表します。

### Lean での証明

```lean
example : TextII.mkInt (3, 1) = TextII.mkInt (5, 3) := by
  apply TextII.intMkEqOfRel
  exact TextII.intPairExample
```

</details>

## 第8問　整数 −3 の二つの表現

(0, 3) と (2, 5) では、どちらも引く分のほうが大きくなります。第7問と同じ方法で、負の整数も比べられますか。

```lean
example : TextII.mkInt (0, 3) = TextII.mkInt (2, 5) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
交差和は 0 + 5 = 3 + 2 です。したがって二組は同値で、どちらの類も −3 を表します。自然数で 0 − 3 を計算すると失われる情報を、組のまま保てました。

### Lean での証明

```lean
example : TextII.mkInt (0, 3) = TextII.mkInt (2, 5) := by
  apply TextII.intMkEqOfRel
  rw [TextII.intRel_iff]
  norm_num
```

</details>

### 紙で考える課題

−3 と 2 を表す自然数の組をそれぞれ三つ以上挙げ、横軸を a、縦軸を b として格子点 (a, b) を描きましょう。同じ整数を表す点が傾き 1 の直線上に並ぶ理由を、交差和と整数の引き算の両方で説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

**右に 1、上に 1 進むと、同じ整数の別の表示が得られます。**

| 表す整数 | 最初の四つの組 | 自然数 $k$ を使ったすべての組 | 点を載せる直線 |
| --- | --- | --- | --- |
| $-3$ | (0, 3)、(1, 4)、(2, 5)、(3, 6) | $(k,k+3)$ | $b=a+3$ |
| $2$ | (2, 0)、(3, 1)、(4, 2)、(5, 3) | $(k+2,k)$ | $b=a-2$ |

![差が −3 の組は丸、差が 2 の組は四角。どちらの列も右へ 1、上へ 1 ずつ進む格子点です。](world26-lattice.svg)

a と b が自然数なので、代表元になるのは直線上の**非負整数の格子点**だけです。整数 $t$ を固定すると、$a-b=t$ は $b=a-t$ と書けるので、直線の傾きは常に 1 です。

二つの組を比較すると、**整数の中で**次の変形ができます。

$$
a+d=b+c \quad\Longleftrightarrow\quad a-b=c-d .
$$

順方向では両辺から $b+d$ を引き、逆方向では両辺に $b+d$ を足します。Lean の自然数の引き算では `(0 : ℕ) - 3` も `(0 : ℕ) - 5` も 0 になるため、差で判定すれば異なる負の整数を同じものと誤って扱ってしまいます。第1問の交差和は自然数のままで計算できます。補足教材の `crossSumIffDifference` は、差を取る前に整数に移しています。

</details>

## 第9問　整数加法は代表元によらない

第7・8問では一つの数を複数の組で表せました。足し算の前に代表元を替えると、和の表す数も変わるでしょうか。

`TextII.intAddPair` は足す分どうし、引く分どうしを足します。二つの入力の同値性から、出力の同値性を確かめます。

```lean
example (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intAddPair p q) (TextII.intAddPair p' q') := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二つの交差和の等式を足して項を並べ替えると、和の代表元どうしの交差和が等しくなります。これで類の上に加法を定められます。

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

第9問で和の類が一つに決まりました。(3, 1) と (4, 1) をそのまま使って足すと、どんな組が得られますか。

`Quotient.liftOn₂` は、二つの代表元での計算と取り替えに関する証明を受け取り、二つの類に対する演算を作ります。

```lean
example : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (7, 2) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
足す分は 3 + 4、引く分は 1 + 1 です。`TextII.intAdd` は和を (7, 2) の類として返します。結果を特定の代表元にそろえる操作は含みません。

### Lean での証明

```lean
example : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (7, 2) := by
  rfl
```

</details>

## 第11問　加法の結果を整数5として表す

第10問の結果 (7, 2) を、引く分が 0 の組で表し直せますか。和を計算する段階と、同じ類だと確かめる段階を区別しましょう。

```lean
example : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (5, 0) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
(7, 2) と (5, 0) は 7 + 0 = 2 + 5 を満たします。代表元を替えて、2 と 3 の和を 5 と読めました。

### Lean での証明

```lean
example : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (5, 0) := by
  rw [TextII.intAddMk]
  apply TextII.intMkEqOfRel
  rw [TextII.intRel_iff]
  norm_num
```

</details>

## 第12問　整数の乗法で第一因子を取り替える

差の積 (a − b)(c − d) を展開すると、足す項と引く項はそれぞれ何ですか。

`TextII.intMulPair` はそれらを二成分にまとめます。まず第二因子を固定し、第一因子だけを同値な組に替えます。

```lean
example (p p' q : TextII.IntPair) (h : TextII.intRel p p') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
(a, b) と (a′, b′) が同値なら a + b′ = b + a′ です。第二因子を (c, d) とすると、積の交差和は一方が (a + b′)c + (b + a′)d、他方が (b + a′)c + (a + b′)d です。係数が等しいので二つの積は同値です。

### Lean での証明

```lean
example (p p' q : TextII.IntPair) (h : TextII.intRel p p') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q) := by
  rw [TextII.intRel_iff] at h
  rw [TextII.intMul_balance]
  rw [h]
```

</details>

## 第13問　代表元の乗法は可換

第12問を第二因子の取り替えにも使うため、二つの因子を交換してみます。積の組は成分ごとに一致するでしょうか。

```lean
example (p q : TextII.IntPair) : TextII.intMulPair p q = TextII.intMulPair q p := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第一成分は ac + bd、第二成分は ad + bc です。因子を交換しても各成分は同じです。今回は同値類に移る前に組どうしが一致しました。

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

## 第14問　整数の乗法で両方の因子を取り替える

第12問で替えられるのは第一因子です。第13問の交換を挟むと、第二因子も同じ定理で替えられますか。

```lean
example (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q') := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
まず第一因子だけを同値な代表元に替えます。次に各積の因子を交換してから、同じ議論で残りの因子を替えます。二つの同値性を推移性でつなぐと、両因子を替えても積の類は変わりません。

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

第14問によって乗法も商型に移せます。2 と −3 を掛けるとき、組のどちらの成分が大きくなりますか。

```lean
example : TextII.intMul (TextII.mkInt (3, 1)) (TextII.mkInt (0, 3)) = TextII.mkInt (3, 9) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
足す分は 3 × 0 + 1 × 3 = 3、引く分は 3 × 3 + 1 × 0 = 9 です。(3, 9) は期待どおり −6 を表します。

### Lean での証明

```lean
example : TextII.intMul (TextII.mkInt (3, 1)) (TextII.mkInt (0, 3)) = TextII.mkInt (3, 9) := by
  rfl
```

</details>

## 第16問　符号の反転も代表元によらない

(a, b) の二成分を交換すると、差の符号はどうなりますか。この操作がどの代表元でも同じ答えを与えるか調べます。

```lean
example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel (p.2, p.1) (q.2, q.1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二組の成分をそれぞれ交換すると、交差和の等式の左右が逆になるだけです。同値な組を交換しても同値なので、類の上で反数を定められます。

### Lean での証明

```lean
example (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel (p.2, p.1) (q.2, q.1) := by
  rw [TextII.intRel_iff] at h
  rw [TextII.intRel_iff]
  exact h.symm
```

</details>

## 第17問　整数の符号を反転する

第16問の成分交換を `TextII.mkInt (3, 1)` に使うと、どの組で反数を表せますか。

今回は入力が一つなので、商型に操作を移す関数は `Quotient.liftOn` です。

```lean
example : TextII.intNeg (TextII.mkInt (3, 1)) = TextII.mkInt (1, 3) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
(3, 1) の表す数は 2 です。成分を交換した (1, 3) は −2 を表します。第16問により、別の代表元から始めても同じ反数になります。

### Lean での証明

```lean
example : TextII.intNeg (TextII.mkInt (3, 1)) = TextII.mkInt (1, 3) := by
  rfl
```

</details>

## 第18問　分母の非零条件

整数を作るときは自然数の組をすべて使いました。分数を表す整数の組では、第二成分にどんな条件が要りますか。

`TextII.RatPair` の分母 `p.2` は値 `p.2.val` と条件の証明を一緒に持ちます。画面では分母の値が `↑p.2` と表示されることがあります。

```lean
example (p : TextII.RatPair) : p.2.val ≠ 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
分母が 0 でないことは組を作るときに確認してあります。`p.2.property` がその証明です。第21問で、この条件がどこに必要かを確かめます。

### Lean での証明

```lean
example (p : TextII.RatPair) : p.2.val ≠ 0 := by
  exact p.2.property
```

</details>

## 第19問　有理数の関係：反射性

第1問では差を交差和で比較しました。分数 a/b と c/d を割り算なしで比べるなら、どの二つの積を比べますか。

`TextII.ratRel` は交差積の一致を表します。まず同じ分数を両側に置きます。

```lean
example (p : TextII.RatPair) : TextII.ratRel p p := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
同じ分数の交差積は ab と ba です。整数の乗法の交換法則から反射性が従います。ここではまだ分母を消していません。

### Lean での証明

```lean
example (p : TextII.RatPair) : TextII.ratRel p p := by
  rw [TextII.ratRel_iff]
  ring
```

</details>

## 第20問　有理数の関係：対称性

第19問で比較した二つの分数を入れ替えると、交差積の等式の左右はどう変わりますか。

`linear_combination` は、仮定の左辺と右辺の差を指定した係数倍だけ足し、目標の両辺の差と一致するかを確かめます。

```lean
example (p q : TextII.RatPair) (h : TextII.ratRel p q) : TextII.ratRel q p := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
ad = bc から cb = da を得ます。各辺の積を並べ替えると、左辺から右辺を引いた式は元の式の −1 倍です。これを `linear_combination -h` と書きました。

### Lean での証明

```lean
example (p q : TextII.RatPair) (h : TextII.ratRel p q) : TextII.ratRel q p := by
  rw [TextII.ratRel_iff] at h
  rw [TextII.ratRel_iff]
  linear_combination -h
```

</details>

## 第21問　有理数の関係：非零分母による消去

三つの分数 a/b、c/d、e/f で ad = bc と cf = de が分かっています。両端について af = be を得るには、どの分母を消す必要がありますか。

`apply mul_right_cancel₀ hd` は `hd : d ≠ 0` を使い、両辺に d を掛けた等式を新しい目標にします。

```lean
example (p q r : TextII.RatPair) (hp : TextII.ratRel p q) (hq : TextII.ratRel q r) : TextII.ratRel p r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
ad = bc を f 倍し、cf = de を b 倍すると adf = bcf = bde です。ここで d ≠ 0 を使って d を消せば af = be となります。分母の条件が推移性を支えています。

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

## 第22問　分数 1/2 と 2/4 は同じ類に入る

第19〜21問で同値関係がそろいました。1/2 と 2/4 のように、約分前後で異なる組を同じ数として扱えるでしょうか。

`TextII.frac a b hb` は分母の証明 `hb` を持つ組、`TextII.mkRat` はその組を商型 `TextII.MyRat` の元にする写像です。

```lean
example : TextII.mkRat (TextII.frac 1 2 (by norm_num)) = TextII.mkRat (TextII.frac 2 4 (by norm_num)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
1 × 4 = 2 × 2 なので、(1, 2) と (2, 4) は同値です。同値な代表元の類は等しいため、1/2 と 2/4 は同じ有理数を表します。

### Lean での証明

```lean
example : TextII.mkRat (TextII.frac 1 2 (by norm_num)) = TextII.mkRat (TextII.frac 2 4 (by norm_num)) := by
  apply Quotient.sound
  change (1 : ℤ) * 4 = 2 * 2
  norm_num
```

</details>

## 第23問　分母 0 を許すときの (1, 1) と (0, 0)

第18問の制限を外す実験です。分母が 0 でも交差積の式だけなら書けます。(1, 1) と (0, 0) を比べると何が起こりますか。

`TextII.rawRatRel` は整数の組をすべて受け付けます。(0, 0) に分数としての値は与えません。

```lean
example : TextII.rawRatRel (1, 1) (0, 0) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
左辺も右辺も 0 です。交差積という条件だけを見ると、(1, 1) は (0, 0) と関係を持ちます。

### Lean での証明

```lean
example : TextII.rawRatRel (1, 1) (0, 0) := by
  change (1 : ℤ) * 0 = 1 * 0
  norm_num
```

</details>

## 第24問　分母 0 を許すときの (0, 0) と (2, 1)

今度は (0, 0) を左に、(2, 1) を右に置きます。第23問と共通の組は二つの交差積にどう現れますか。

```lean
example : TextII.rawRatRel (0, 0) (2, 1) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
0 × 1 = 0 × 2 です。第23問と合わせると、(1, 1) から (0, 0) を通って (2, 1) までつながります。

### Lean での証明

```lean
example : TextII.rawRatRel (0, 0) (2, 1) := by
  change (0 : ℤ) * 1 = 0 * 2
  norm_num
```

</details>

## 第25問　分母 0 を許すと推移性が壊れる

第23・24問のつながりから、両端の (1, 1) と (2, 1) も関係を持つと言えるでしょうか。第21問で消した因子に注目してください。

```lean
example : ¬ TextII.RelTrans TextII.rawRatRel := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
(1, 1) と (0, 0)、(0, 0) と (2, 1) の間ではそれぞれ交差積が一致します。推移性があれば 1 × 1 = 1 × 2 となり、矛盾します。中央の分母が 0 なので第21問の消去ができません。

### Lean での証明

```lean
example : ¬ TextII.RelTrans TextII.rawRatRel := by
  intro h
  have he := h (1, 1) (0, 0) (2, 1) TextII.rawRatFirst TextII.rawRatSecond
  change (1 : ℤ) * 1 = 1 * 2 at he
  norm_num at he
```

</details>

### 紙で考える課題

分母に 0 を許すと、なぜ (0, 0) を介してどんな二組でもつながるのでしょうか。第23・24問の両端の組を比べた後、第21問でどの因子を消していたかを式で示し、分母の制限が推移性をどう回復するか説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

**(0, 0) を間に置くと、二つの比較から両端の情報が消えます。**

任意の整数の組 $(a,b)$ と $(e,f)$ について、$(a,b)$ と $(0,0)$ の比較は $a\cdot 0=b\cdot 0$、$(0,0)$ と $(e,f)$ の比較は $0\cdot f=0\cdot e$ です。どちらも $0=0$ になります。

| 比較する二組 | 交差積の等式 | 真偽 |
| --- | --- | --- |
| (1, 1) と (0, 0) | $1\cdot0=1\cdot0$ | 真 |
| (0, 0) と (2, 1) | $0\cdot1=0\cdot2$ | 真 |
| (1, 1) と (2, 1) | $1\cdot1=1\cdot2$ | 偽 |

では、中間の組を $(c,d)$ として第21問の計算を追います。両端を $(a,b),(e,f)$ とすると、二つの仮定は $ad=bc$ と $cf=de$ です。最初の式に $f$ を、次の式に $b$ を掛けると

$$
(af)d=(ad)f=(bc)f=b(cf)=b(de)=(be)d
$$

となります。$d\ne0$ なら両辺から $d$ を消して $af=be$ です。$d=0$ では $0=0$ しか残りません。どの組も中間に来る可能性があるので、`TextII.RatPair` ではすべての組の分母を非零にしています。補足教材の `throughZero` と `cancelMiddle` がこの二つの場合に対応します。

</details>

## 第26問　有理数の加法と第一代表元

非零の分母に戻り、a/b と c/d を通分して足します。最初の分数だけを同値な表示に替えたとき、和の交差積に分母 d は何回現れますか。

```lean
example (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
通分した分子には d が掛かり、交差積では分母からもう一つ d が現れます。共通する項を除くと、第一項の交差積の等式を d² 倍したものが残ります。

### Lean での証明

```lean
example (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q) := by
  rw [TextII.ratRel_iff] at hp
  simp only [TextII.ratRel_iff, TextII.ratAddPair]
  linear_combination (q.2.val ^ 2) * hp
```

</details>

## 第27問　有理数の加法と第二代表元

第26問と逆に第二項だけを取り替えます。今度はどちらの分母が二つの和に共通しますか。

```lean
example (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p q') := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第一項の分母を b とすると、第二項の交差積の等式を b² 倍すれば十分です。これで左右どちらの項も別々に取り替えられます。

### Lean での証明

```lean
example (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p q') := by
  rw [TextII.ratRel_iff] at hq
  simp only [TextII.ratRel_iff, TextII.ratAddPair]
  linear_combination (p.2.val ^ 2) * hq
```

</details>

## 第28問　有理数の加法は代表元によらない

第26・27問をどの順につなげると、二つの分数を同時に取り替えた結果を比べられますか。

```lean
example (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q') := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第一項を替えてから第二項を替えると、それぞれの段階で和の同値性が保たれます。推移性により、最初と最後の和は同じ類です。

### Lean での証明

```lean
example (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q') := by
  apply TextII.ratRelTrans _ (TextII.ratAddPair p' q) _
  exact TextII.ratAddLeft p p' q hp
  exact TextII.ratAddRight p' q q' hq
```

</details>

## 第29問　有理数の乗法と第一代表元

乗法では通分せず、分子どうしと分母どうしを掛けます。第一因子の取り替えを示す係数は、第26問の加法とどう違いますか。

```lean
example (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第二因子が c/d なら、第一因子の交差積の等式を cd 倍します。c が 0 の場合にもこの議論が使えます。

### Lean での証明

```lean
example (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q) := by
  rw [TextII.ratRel_iff] at hp
  simp only [TextII.ratRel_iff, TextII.ratMulPair]
  linear_combination (q.1 * q.2.val) * hp
```

</details>

## 第30問　有理数の乗法と第二代表元

第29問で固定していた第二因子を今度は取り替えます。第一因子のどの二数が係数に現れるでしょうか。

```lean
example (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p q') := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
第一因子が a/b なら、第二因子の交差積の等式を ab 倍すればよいと分かりました。これで両側の取り替えがそろいました。

### Lean での証明

```lean
example (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p q') := by
  rw [TextII.ratRel_iff] at hq
  simp only [TextII.ratRel_iff, TextII.ratMulPair]
  linear_combination (p.1 * p.2.val) * hq
```

</details>

## 第31問　有理数の乗法は代表元によらない

第28問では一方の代表元だけを替えた和を中間に置きました。積については、どの組を中間に置けばよいでしょうか。

```lean
example (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q') := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
第一因子を替えても積は同値であり、続いて第二因子を替えても同値です。交差積による関係は推移的なので、どちらの代表元を選んでも積は同じ類になります。

### Lean での証明

```lean
example (p q p' q' : TextII.RatPair) (hp : TextII.ratRel p p') (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q') := by
  apply TextII.ratRelTrans _ (TextII.ratMulPair p' q) _
  exact TextII.ratMulLeft p p' q hp
  exact TextII.ratMulRight p' q q' hq
```

</details>

## 第32問　商型上の加法で 1/2 + 1/2 を計算する

第28問を使って商型上の加法が定まりました。1/2 と 1/2 を足すとき、`TextII.ratAddPair` が作る分子と分母は何ですか。

```lean
example : TextII.ratAdd (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 1 2 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
通分すると分子は 1 × 2 + 2 × 1 = 4、分母は 2 × 2 = 4 です。4/4 と 1/1 の交差積が等しいので、和は 1 です。

### Lean での証明

```lean
example : TextII.ratAdd (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 1 2 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  apply Quotient.sound
  change (4 : ℤ) * 1 = 4 * 1
  norm_num
```

</details>

## 第33問　商型上の乗法で 1/2 × 2/1 を計算する

第32問の和に続き、今度は 1/2 に 2/1 を掛けます。計算で得られる組は第32問の組と同じでしょうか。類はどうでしょうか。

```lean
example : TextII.ratMul (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 2 1 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
積の代表元は (2, 2) で、第32問の (4, 4) と異なります。それでも両方が (1, 1) と同じ類なので、どちらの答えも 1 です。

### Lean での証明

```lean
example : TextII.ratMul (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 2 1 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  apply Quotient.sound
  change (2 : ℤ) * 1 = 2 * 1
  norm_num
```

</details>

## 第34問　定数列は Cauchy 列

定数列では、離れた二つの番号を選んでも項の差はどうなるでしょうか。

これからは Lean の有理数 `ℚ` を使います。`TextII.RatCauchy` は、どんな正の誤差 ε に対しても、ある番号 N 以降の任意の二項の距離が ε 未満になるという条件です。

`TextII.constRawSeq a : ℕ → ℚ` は、どの番号にも有理数 a を返す数列です。二つの番号 m と n に対して各項を書き出し、Cauchy 条件を満たすことを示しましょう。

```lean
example (a : ℚ) : TextII.RatCauchy (TextII.constRawSeq a) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
どの二項の距離も 0 で、正の ε より小さくなります。開始番号は ε によらず 0 で十分なので、定数列は Cauchy 列です。

次の問題では、数列 `TextII.constRawSeq a` と今示した条件の証明 `TextII.constCauchy a` を組にします。

### Lean での証明

```lean
example (a : ℚ) : TextII.RatCauchy (TextII.constRawSeq a) := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro m n hm hn
  simp only [TextII.constRawSeq, sub_self, abs_zero]
  exact hε
```

</details>

## 第35問　Cauchy 列の関係：反射性

第34問では一つの列の二つの番号を比べました。二つの列が同じ実数を表すかどうかは、どの項を比べればよいでしょうか。

`TextII.CauchySeq` の元は、数列と Cauchy 条件の証明の組です。例えば `TextII.constSeq a` は第34問を使って `⟨TextII.constRawSeq a, TextII.constCauchy a⟩` と作ります。画面の `↑(TextII.constSeq a)` は、この組から取り出した数列です。

`TextII.seqRel q r` は、同じ番号の項の差の絶対値が 0 に近づくことです。まず左右を同じ列にします。

```lean
example (q : TextII.CauchySeq) : TextII.seqRel q q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の正の ε に対し、開始番号を 0 とします。同じ番号の項どうしの距離は常に 0 なので ε 未満です。したがってどの Cauchy 列も自分自身と同値です。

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

## 第36問　Cauchy 列の関係：対称性

第35問の二列を別のものにし、比較する順序を入れ替えます。差の符号が逆になっても変わらない量は何ですか。

```lean
example (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.seqRel r q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
差の絶対値は二列を交換しても同じです。もとの向きで使えた開始番号が、逆向きでもそのまま使えます。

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

二列の間にもう一列を挟みます。二つの距離がそれぞれ ε/2 未満なら、両端の距離をどう評価できますか。

まず同じ番号の三項を有理数 a、b、c として取り出して考えます。

```lean
example (a b c ε : ℚ) (ha : |a - b| < ε / 2) (hb : |b - c| < ε / 2) : |a - c| < ε := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
三角不等式から `|a - c| ≤ |a - b| + |b - c|` です。右辺は ε/2 + ε/2 = ε より小さいので、両端の距離も ε 未満です。

### Lean での証明

```lean
example (a b c ε : ℚ) (ha : |a - b| < ε / 2) (hb : |b - c| < ε / 2) : |a - c| < ε := by
  have ht := abs_sub_le a b c
  linarith
```

</details>

## 第38問　Cauchy 列の関係：推移性

第37問を数列に使うと、二つの評価が始まる番号は別々に出てきます。どこから先なら同じ項に両方の評価を使えますか。

```lean
example (q r s : TextII.CauchySeq) (hqr : TextII.seqRel q r) (hrs : TextII.seqRel r s) : TextII.seqRel q s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各組で距離を ε/2 未満にできる番号を N₁、N₂ とします。大きいほうの番号以降では両方の評価が使えるので、第37問から両端の距離は ε 未満です。これで推移性が示せました。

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

## 第39問　Cauchy 列の同値性から商型の等号へ

第35・36・38問から、列を同値類にまとめられます。整数や有理数を作ったときと同じく、類の等号には何を示せば十分でしょうか。

有理 Cauchy 列の商型を `TextII.MyReal`、列をその類に送る写像を `TextII.mkReal` と書きます。

```lean
example (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.mkReal q = TextII.mkReal r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`TextII.seqRel q r` が成り立てば、`TextII.mkReal q = TextII.mkReal r` です。二つの数列のすべての項が一致する必要はありません。

### Lean での証明

```lean
example (q r : TextII.CauchySeq) (h : TextII.seqRel q r) : TextII.mkReal q = TextII.mkReal r := by
  exact Quotient.sound h
```

</details>

## 第40問　逆数は任意の正の誤差より小さくなる

1/(n + 1) を正の誤差 ε より小さくするには、分母をどれだけ大きくすればよいでしょうか。

`TextII.recip n` の分母の `↑n` は自然数を有理数に移した値です。`show P by …` は途中で示す命題を P と指定する書き方です。

```lean
example (ε : ℚ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |TextII.recip n| < ε := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
Archimedes 性から 1/ε より大きい自然数 N を取れます。n ≥ N なら n + 1 > 1/ε なので、0 < 1/(n + 1) < ε です。分母に 1 を加えることで n = 0 の項も定義できます。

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

## 第41問　1 に近づく列は Cauchy 列

第40問の逆数を 1 に足した列 `TextII.nearOne` を考えます。二項がどちらも 1 に近いとき、二項どうしの距離も小さくなるでしょうか。

```lean
example : TextII.RatCauchy TextII.nearOne := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1 + 1/(n + 1) の二項を引くと、共通の 1 は消えます。第40問で二つの逆数の絶対値をそれぞれ ε/2 未満にすれば、三角不等式によって二項の距離は ε 未満です。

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

## 第42問　定数列 1 と近似列は同値

第41問で一列の二項を比べました。今度は定数列 1 と `TextII.nearOneSeq` の同じ番号の項を比べます。第40問にはどの誤差を渡せばよいでしょうか。

```lean
example : TextII.seqRel (TextII.constSeq 1) TextII.nearOneSeq := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
二列の差の絶対値は 1/(n + 1) です。第40問によってどんな正の ε よりも小さくできるので、二列は同値です。

### Lean での証明

```lean
example : TextII.seqRel (TextII.constSeq 1) TextII.nearOneSeq := by
  intro ε hε
  rcases TextII.recipSmall ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  unfold TextII.constSeq
  change |1 - (1 + TextII.recip n)| < ε
  have he : 1 - (1 + TextII.recip n) = -TextII.recip n := by ring
  rw [he, abs_neg]
  exact hN n hn
```

</details>

## 第43問　異なる Cauchy 列が同じ実数を表す

第42問の二列はどの番号でも値が違います。それでも第39問で同じ実数を表すことを示せますか。

```lean
example : TextII.mkReal (TextII.constSeq 1) = TextII.mkReal TextII.nearOneSeq := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
各項の値は違っても、差が 0 に近づくため、二列は同じ類に入ります。等しいのは `TextII.MyReal` の二つの元です。

### Lean での証明

```lean
example : TextII.mkReal (TextII.constSeq 1) = TextII.mkReal TextII.nearOneSeq := by
  exact TextII.seqMkEq _ _ TextII.nearOneRel
```

</details>

## 第44問　異なる定数列は同値でない

第43問のような一致は、値が異なる二つの定数列でも起こりますか。二列の距離と全く同じ大きさを誤差に指定したらどうなるか考えましょう。

```lean
example (q r : ℚ) (hne : q ≠ r) : ¬ TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
定数 q と r が異なれば、距離 d = |q − r| は正です。二列が同値なら、誤差を d に取ると、ある番号以降の距離は d 未満です。しかしどの項でも距離は d なので、d < d となり矛盾します。

### Lean での証明

```lean
example (q r : ℚ) (hne : q ≠ r) : ¬ TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := by
  intro h
  have hd : q - r ≠ 0 := sub_ne_zero.mpr hne
  have hp : 0 < |q - r| := abs_pos.mpr hd
  rcases h |q - r| hp with ⟨N, hN⟩
  have he := hN N (le_refl N)
  unfold TextII.constSeq at he
  exact (lt_irrefl _) he
```

</details>

### 紙で考える課題

第42問とは反対側から近づく数列 aₙ = 1 − 1/(n + 1) を考えます。Cauchy 条件を確かめ、定数列 1 と同じ実数を表すことを示しましょう。小数の 0.999… = 1 と共通する点は何ですか。異なる定数列との違いも説明してください。

<details>
<summary>紙の課題の解答例を開く</summary>

**列の各項と、その列が表す実数を区別します。** $u_n=1/(n+1)$、$a_n=1-u_n$ と書きます。$n$ は 0 から始めます。

| $n$ | 下から近づく $a_n$ | 定数列 | 第41問の $1+u_n$ | 1 からの距離 $u_n$ |
| --- | --- | --- | --- | --- |
| 0 | $0$ | $1$ | $2$ | $1$ |
| 1 | $1/2$ | $1$ | $3/2$ | $1/2$ |
| 2 | $2/3$ | $1$ | $4/3$ | $1/3$ |
| 3 | $3/4$ | $1$ | $5/4$ | $1/4$ |

1. **Cauchy 条件**　任意の $\varepsilon>0$ に対し、第40問で $n\ge N$ なら $u_n<\varepsilon/2$ となる $N$ を取ります。$m,n\ge N$ なら $\lvert a_m-a_n\rvert=\lvert u_n-u_m\rvert\le u_n+u_m<\varepsilon$ です。補足教材の `fromBelowCauchy` では、差が第41問の列の添字を逆にした差と一致することも使っています。
2. **定数列との同値性**　$\lvert a_n-1\rvert=u_n$ です。今度は第40問を $\varepsilon$ に使うだけで、ある番号から先の距離が $\varepsilon$ 未満になります。したがって `belowSame` のとおり二列は同じ実数を表します。
3. **小数との対応**　9 を $k$ 桁並べた有限小数は $9/10+\cdots+9/10^k=1-10^{-k}$ です。これは $a_{10^k-1}$ そのものです。どの有限小数も 1 より小さいままですが、1 との距離 $10^{-k}$ は 0 に近づきます。無限小数はこの列の極限を表すので $0.999\ldots=1$ です。
4. **第44問との違い**　異なる定数 q と r では距離 $\lvert q-r\rvert$ が一定で正です。誤差にその距離を指定した時点で、何項先でも厳密な不等式が成り立ちません。

</details>

## 第45問　有理数の切断：非空

同じ実数を表す列をまとめる方法に続いて、その数より小さい有理数を集める方法を考えます。有理数 r を境にした集合の中に、必ず元を見つけられますか。

`TextII.rationalCut r` は `q < r` を満たす有理数 q の集合です。第45〜48問で Dedekind 切断の四条件を一つずつ調べます。

```lean
example (r : ℚ) : (TextII.rationalCut r).Nonempty := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
例えば r − 1 は有理数で、r − 1 < r です。したがって r より小さい有理数の集合は空ではありません。

### Lean での証明

```lean
example (r : ℚ) : (TextII.rationalCut r).Nonempty := by
  refine ⟨r - 1, ?_⟩
  change r - 1 < r
  linarith
```

</details>

## 第46問　有理数の切断：全体ではない

第45問では境界より小さい数を取りました。集合が有理数全体ではないことを示すには、どんな元が一つあれば十分でしょうか。

```lean
example (r : ℚ) : ∃ x : ℚ, x ∉ TextII.rationalCut r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
端点 r 自身が入るには r < r が必要です。これは成り立たないので、r は集合の外にあります。

### Lean での証明

```lean
example (r : ℚ) : ∃ x : ℚ, x ∉ TextII.rationalCut r := by
  refine ⟨r, ?_⟩
  exact lt_irrefl r
```

</details>

## 第47問　有理数の切断：下方閉性

一度境界の左側に入ったら、さらに左へ進んで集合の外に出ることはあるでしょうか。この性質を下方閉性と呼びます。

```lean
example (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∀ y : ℚ, y < x → y ∈ TextII.rationalCut r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
y < x かつ x < r なら、不等号の推移性から y < r です。したがって y も同じ集合に入ります。

### Lean での証明

```lean
example (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∀ y : ℚ, y < x → y ∈ TextII.rationalCut r := by
  intro x hx y hy
  exact lt_trans hy hx
```

</details>

## 第48問　有理数の切断：さらに大きい元

第47問では小さいほうへ動きました。今度は x より大きく、しかもまだ境界 r に届かない有理数を作れますか。

```lean
example (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∃ y ∈ TextII.rationalCut r, x < y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
例えば x と r の中点は有理数で、x < (x + r)/2 < r です。どの元からも集合の中でより大きな元に進めるので、最大元はありません。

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

## 第49問　有理数の切断の四条件をまとめる

第45〜48問で得た四つの結果は、`TextII.IsCut` のどの条件に対応しますか。

この教材では、空でなく、全体でもなく、下に閉じ、どの元にもそれより大きい元がある集合を Dedekind 切断と呼びます。

```lean
example (r : ℚ) : TextII.IsCut (TextII.rationalCut r) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
r − 1 は集合に入り、r は入りません。不等号の推移性から下方閉性が成り立ちます。また x < r なら x と r の中点は x より大きく、集合に残ります。四条件がそろうので、有理数 r はこの切断で表せます。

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

## 第50問　2 未満の有理数の集合に最大元はない

2 は有理数です。それでも 2 未満の有理数のうち、2 に最も近いものを選べないのはなぜでしょうか。

```lean
example : ∀ x ∈ TextII.rationalCut 2, ∃ y ∈ TextII.rationalCut 2, x < y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の x < 2 に対して x と 2 の中点は x より大きく 2 未満です。したがって 2 は上限ですが、集合の最大元はありません。

### Lean での証明

```lean
example : ∀ x ∈ TextII.rationalCut 2, ∃ y ∈ TextII.rationalCut 2, x < y := by
  exact TextII.rationalCutLarger 2
```

</details>

## 第51問　閉じた下方集合は切断でない

第50問のような集合に端点まで加えると、切断の四条件のどれが失われるでしょうか。

```lean
example (r : ℚ) : ¬ TextII.IsCut {q : ℚ | q ≤ r} := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
r 以下の集合には r が属します。切断なら r より大きい元 y を集合内に取れますが、所属条件から y ≤ r です。よってこの集合は切断ではありません。

### Lean での証明

```lean
example (r : ℚ) : ¬ TextII.IsCut {q : ℚ | q ≤ r} := by
  intro h
  have hr : r ∈ ({q : ℚ | q ≤ r} : Set ℚ) := le_refl r
  rcases h.2.2.2 r hr with ⟨y, hy, hlt⟩
  exact (not_lt_of_ge hy) hlt
```

</details>

## 第52問　√2 の切断は空でない

境界を有理数で書かずに、√2 より小さい側をどう指定できるでしょうか。

`TextII.sqrtCut` は `q ≤ 0 ∨ q ^ 2 < 2` を満たす有理数の集合です。例えば −3 も入れたいので、平方だけで決めずに非正の数をすべて含めます。まず中の元を一つ探します。

```lean
example : TextII.sqrtCut.Nonempty := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
0 は 0 以下なので、選言の左側を満たします。したがってこの集合は空ではありません。

### Lean での証明

```lean
example : TextII.sqrtCut.Nonempty := by
  refine ⟨0, ?_⟩
  rw [TextII.mem_sqrtCut]
  left
  exact le_refl 0
```

</details>

## 第53問　√2 の切断に属さない有理数

第52問の集合に入らない有理数を一つ探します。所属の二つの条件を両方とも満たさない数はどこにありますか。

```lean
example : ∃ x : ℚ, x ∉ TextII.sqrtCut := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
例えば 2 は正で、平方は 4 です。非正でも平方が 2 未満でもないので、この集合は有理数全体とは異なります。

### Lean での証明

```lean
example : ∃ x : ℚ, x ∉ TextII.sqrtCut := by
  refine ⟨2, ?_⟩
  rw [TextII.mem_sqrtCut]
  norm_num
```

</details>

## 第54問　√2 の切断の下方閉性

第47問では不等式をつなぐだけで下方閉性が示せました。平方を使う今回、より小さい数 y の符号を先に調べるのはなぜでしょうか。

```lean
example : ∀ x ∈ TextII.sqrtCut, ∀ y : ℚ, y < x → y ∈ TextII.sqrtCut := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
x が切断に入り y < x とします。y ≤ 0 なら y は入ります。0 < y なら x も正なので x² < 2 です。(x − y)(x + y) > 0 より y² < x² < 2 となり、この場合も y は入ります。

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

## 第55問　更新式と元の値の差

第48問では境界との中点を使えました。境界が分からない今回は、正の有理数 q を `TextII.sqrtStep q = (2 * q + 2) / (q + 2)` に動かします。値が増えるかどうかをどの差で判定できますか。

`field_simp [hd]` は、分母が 0 でないという証明 `hd` を使って分母を払います。

```lean
example (q : ℚ) (h : 0 < q) : TextII.sqrtStep q - q = (2 - q ^ 2) / (q + 2) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
更新後からもとの値を引くと (2 − q²)/(q + 2) です。分母が正なので、増減を知るには q² と 2 の大小を比べれば十分です。

### Lean での証明

```lean
example (q : ℚ) (h : 0 < q) : TextII.sqrtStep q - q = (2 - q ^ 2) / (q + 2) := by
  have hd : q + 2 ≠ 0 := by linarith
  unfold TextII.sqrtStep
  field_simp [hd] <;> ring
```

</details>

## 第56問　更新式の平方と 2 の差

第55問で動く向きが分かりました。動きすぎて境界を越えないかを確かめるには、更新後の平方と 2 の差をどう書けばよいでしょうか。

```lean
example (q : ℚ) (h : 0 < q) : (TextII.sqrtStep q) ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
更新後の平方から 2 を引くと、2(q² − 2)/(q + 2)² になります。q² − 2 に正の数を掛けた形なので、平方と 2 の大小は変わりません。

### Lean での証明

```lean
example (q : ℚ) (h : 0 < q) : (TextII.sqrtStep q) ^ 2 - 2 = 2 * (q ^ 2 - 2) / (q + 2) ^ 2 := by
  have hd : q + 2 ≠ 0 := by linarith
  unfold TextII.sqrtStep
  field_simp [hd] <;> ring
```

</details>

## 第57問　更新式は元より大きい

正の q で q² < 2 なら、更新後の値はどちらへ動きますか。第55問の式を使えば、分数を展開し直さずに済みます。

```lean
example (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : q < TextII.sqrtStep q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
分子 2 − q² も分母 q + 2 も正です。したがって更新後の値はもとの q より大きくなります。

### Lean での証明

```lean
example (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : q < TextII.sqrtStep q := by
  have he := TextII.sqrtStepDiff q h
  have hp : 0 < (2 - q ^ 2) / (q + 2) := div_pos (by linarith) (by linarith)
  linarith
```

</details>

## 第58問　更新後の平方も 2 未満

第57問で大きくなった値はまだ切断の中でしょうか。第56問で求めた差の符号を読みましょう。

```lean
example (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : (TextII.sqrtStep q) ^ 2 < 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
q² − 2 が負なら更新後の平方から 2 を引いた値も負です。更新後も平方は 2 未満で、切断の中に残ります。

### Lean での証明

```lean
example (q : ℚ) (h : 0 < q) (hs : q ^ 2 < 2) : (TextII.sqrtStep q) ^ 2 < 2 := by
  have he := TextII.sqrtStepSquare q h
  have hn : 2 * (q ^ 2 - 2) / (q + 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith
```

</details>

## 第59問　√2 の切断には最大元がない

第57・58問の更新式は、正の元に使えます。切断の元が 0 以下のときは、どのようにしてそれより大きな元を探せばよいでしょうか。

```lean
example : ∀ q ∈ TextII.sqrtCut, ∃ r ∈ TextII.sqrtCut, q < r := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
非正の元からは、例えば 1 に進めます。正の元からは第57・58問によって、より大きく、しかも切断に残る有理数に進めます。したがって、切断全体に最大元はありません。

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

## 第60問　√2 に対応する Dedekind 切断

第49問の有理数の切断では境界 r を指定しました。今回は境界の値を先に用意せず、四つの条件をそろえられたでしょうか。

```lean
example : TextII.IsCut TextII.sqrtCut := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
0 は集合に入り、2 は入りません。第54問から下方閉性が、第59問から各元より大きい元の存在が分かります。したがって有理数の符号と平方だけで定めたこの集合は Dedekind 切断です。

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

## 第61問　√2 の切断の上界を見つける

第60問の切断を上から抑える有理数を探します。正の s で s² > 2 と分かっていれば、切断のどの元も s 以下と言えるでしょうか。

```lean
example (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : ∀ x ∈ TextII.sqrtCut, x ≤ s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
切断の元が非正なら正の s 以下です。正の元 x が s を超えると、x² > s² > 2 となり、所属条件と矛盾します。よって s は上界です。ここで使った背理法の対象 `x ≤ s` は有理数の大小なので判定できます。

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

## 第62問　より小さな上界を作る

第61問の上界は、もっと小さくできるでしょうか。第55・56問の二つの式を、今度は平方が 2 を超える側で使います。

```lean
example (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : 0 < TextII.sqrtStep s ∧ TextII.sqrtStep s < s ∧ 2 < (TextII.sqrtStep s) ^ 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
正の s が s² > 2 を満たすなら、更新後も正で平方は 2 を超えます。しかも更新後の値は s より小さくなります。第61問を再び適用できるので、より小さい上界が得られます。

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

## 第63問　√2 の切断には有理数の上限がない

上界はあるのに、その中で最小のものがないということが起こるでしょうか。第60問の切断について、上限を有理数の中で探します。

ここでは平方が 2 になる有理数はないことを、仮定 `hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2` として与えます。`IsLUB` の二つの条件は、上界であることと、どの上界以下でもあることです。

```lean
example (hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2) : ¬ ∃ s : ℚ, IsLUB TextII.sqrtCut s := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
1 は切断に属するので、上限候補 s は正です。s² < 2 なら、更新後の値は切断内にあり s より大きく、上界の条件に反します。s² > 2 なら、更新後の値は s より小さな上界となり、最小性に反します。s² = 2 は仮定で除かれます。したがってこの切断には有理数の上限がありません。

`by_cases` で調べたのは有理数の大小です。この分岐には、任意の命題についての古典的な排中律を持ち込む必要はありません。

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

補足教材の `#print axioms TextII.sqrtCutNoSup` には、`propext`、`Classical.choice`、`Quot.sound` が現れます。これは使用した補題や型の実装も含めた依存先です。ここでの有理数の大小の判定自体には、任意の命題に対する排中律は要りません。

</details>

### 紙で考える課題

1 から始め、`TextII.sqrtStep` を 2 回適用して、値とその平方を表にしましょう。何回続けても値が増え、平方が 2 未満にとどまるのはなぜですか。さらに、この数列に有理数の上限がないことを示し、第63問の切断全体についても結論を導いてください。平方が 2 の有理数が存在しないことは仮定して構いません。

<details>
<summary>紙の課題の解答例を開く</summary>

**更新式で作る数列と、切断のすべての元を比べます。** $F(q)=(2q+2)/(q+2)$、$q_0=1$、$q_{n+1}=F(q_n)$ と置きます。ここでは第63問と同じく、平方が 2 の有理数は存在しないと仮定します。

| $n$ | $q_n$ の計算 | $q_n^2$ | $2-q_n^2$ |
| --- | --- | --- | --- |
| 0 | $1$ | $1$ | $1$ |
| 1 | $F(1)=4/3$ | $16/9$ | $2/9$ |
| 2 | $F(4/3)=(14/3)/(10/3)=7/5$ | $49/25$ | $1/25$ |

**増加と切断への所属。** 第55・56問の二式を使います。

$$
F(q)-q=\frac{2-q^2}{q+2}, \qquad
F(q)^2-2=\frac{2(q^2-2)}{(q+2)^2}.
$$

$0<q$ かつ $q^2<2$ なら、左の差は正、右の差は負です。$q_0=1$ から帰納的に、どの項も正で、$q_n<q_{n+1}$ かつ $q_n^2<2$ です。全項が切断に入り、例えば 2 は切断と列の共通の上界です。

**列の上界なら切断の上界にもなる理由。** 増加するだけでは、有理数の上限がないとは言えません。例えば第44問の紙の課題の列は増加しても上限が 1 です。そこで、列の有理数の上界 $s$ を任意に取り、$s^2$ を調べます。$s\ge q_0=1$ です。

もし $s^2<2$ なら、$0<q_n\le s$ のため、すべての $n$ で

$$
q_{n+1}-q_n=\frac{2-q_n^2}{q_n+2}
\ \ge\ \frac{2-s^2}{s+2}=\delta>0
$$

です。実際、分子は $2-q_n^2\ge 2-s^2>0$、分母は $0<q_n+2\le s+2$ を満たします。最初の $n$ 回の増分を足すと $q_n\ge1+n\delta$ です。Archimedes 性で $n>(s-1)/\delta$ を取れば $q_n>s$ になり、上界に反します。等号 $s^2=2$ も仮定により除けるので、$s^2>2$ です。第61問から $s$ は切断全体の上界です。反対に、全項が切断に入るので、切断の上界は必ず列の上界です。これで両者の有理数の上界は一致します。

**上界を必ず小さくできる理由。** $s>0$、$s^2>2$ のときは二式の符号が先ほどと反対になり、$0<F(s)<s$ かつ $F(s)^2>2$ です。第61・62問より $F(s)$ も上界です。例えば $2$ からは $3/2$、さらに $10/7$ へと小さくできます。どの有理数の上界にもそれより小さい上界があるため、列にも切断にも有理数の上限はありません。実数の中ではこの境界が $\sqrt{2}$ です。

補足教材の `incrementBound` は増分の下限、`upperBoundsAgree` は上界の一致、`approxNoSup` と `cutNoSupViaSeq` はそれぞれの上限の不存在を示します。ゲームの第63問は数列を経由せず、切断に対して直接二つの場合を調べています。

</details>

## 第64問　自然数から自作整数への単射

数の範囲を広げたとき、もとの異なる数が一つになっていないでしょうか。まず自然数 n を (n, 0) の類に送り、入力を区別できるか確かめます。

```lean
example : Function.Injective TextII.natToMyInt := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
(n, 0) と (m, 0) が同じ類なら n + 0 = 0 + m です。よって n = m で、自然数を自作の整数に送る写像は単射です。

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

第64問で整数を表す組の第二成分を 0 に固定しました。整数を分数で表すなら、分母に何を置くのが自然でしょうか。

```lean
example : Function.Injective TextII.intToMyRat := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
分母 1 の分数の類が等しければ、交差積の条件は a × 1 = 1 × b です。したがって a = b となり、整数の違いは有理数の中でも保たれます。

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

第43問では異なる列が同じ実数を表しました。有理数を定数列の類として送るとき、同じことが起きないと言えるのはなぜでしょうか。

```lean
example : Function.Injective TextII.ratToMyReal := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
像が一致すれば定数列は同値です。もとの値が異なるなら第44問と矛盾するので、もとの値も一致します。ここで背理法を使った等号は有理数上で判定できます。

### Lean での証明

```lean
example : Function.Injective TextII.ratToMyReal := by
  intro q r h
  by_contra hne
  have hr : TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := Quotient.exact h
  exact TextII.constNotRel q r hne hr
```

### 第26回のまとめ

#### 差と比を組で表す
整数を表す (a, b) と (c, d) は、交差和が等しいとき、つまり a + d = b + c のときに同値です。例えば (2, 5) は (0, 3) と同じ −3 を表します。分数では交差積 ad = bc を比べます。分母が 0 の組を許すと (0, 0) がどの組ともつながり、推移性が崩れます。非零の分母なら第21問の消去が使えます。

#### 代表元を替えても計算できる理由
二つの入力を同値な組に替えても、和や積の結果が同値なら、結果の類は一つに決まります。`Quotient.liftOn₂` には、代表元で計算する規則と、この取り替えを保証する証明を渡しました。

#### 数列で近づく方法と切断で境界を表す方法
有理 Cauchy 列は、同じ番号の項の差が 0 に近づくとき同じ実数を表します。Dedekind 切断では境界より小さい有理数を集めます。第63問では、平方が 2 になる有理数はないと仮定しました。√2 の切断には上界がありますが、有理数の中には最小の上界がありません。

#### もとの数を区別する
自然数 n は (n, 0) の類、整数 a は分母 1 の分数の類、有理数 q は定数列の類に送れます。三つの写像はいずれも単射です。第64〜66問ではそれぞれ Lean の `ℕ`、`ℤ`、`ℚ` から、今回作った型への写像を調べました。

#### 排中律と選択公理
第54・59・63問の `by_cases` と第61・66問の `by_contra` が扱うのは、判定できる有理数の比較や等号です。これらには一般の排中律を仮定せずに済みます。商型では `Quot.sound` を使い、各類から代表元を一斉に選ぶ必要もありません。ただし Lean で使った補題までたどると、`TextII.sqrtCutNoSup` などの依存先には `Classical.choice` も現れます。

[第27回「構造として数学を見る」](world27.md) では、全単射が演算や順序も保つかを調べます。第26回と第27回の両方を終えると、[第28回「基本演習」](world28.md) に進めます。

</details>
