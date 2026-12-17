# 第3回　含意と同値

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全17問。含意の向きを読み、同値を二方向から証明することが目標です。各問の解答は必要なときだけ開いてください。

## 第1問　偽の仮定を持つ含意

3は4の倍数でも偶数でもありません。それでも「3が4の倍数ならば3は偶数」は真です。仮定が偽なら、その仮定から矛盾を導くことで含意を証明できます。新しい tactic `exfalso` はゴールを `False` に変更します。

```lean
example : (4 : ℤ) ∣ 3 → Even (3 : ℤ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
4 が 3 を割り切る整数の商はありません。前提を満たす場合が一つもないため、含意には反例がありません。結論の「3 は偶数」だけなら偽です。

### Lean での証明

```lean
example : (4 : ℤ) ∣ 3 → Even (3 : ℤ) := by
  intro h
  exfalso
  norm_num at h
```

</details>

## 第2問　含意の結論そのものは偽

前問で証明した含意の結論は「3は偶数」です。本問ではその否定を証明します。整数の偶数条件を余りの条件に直す定理 `Int.even_iff` を使います。

```lean
example : ¬ Even (3 : ℤ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
3 を 2 で割った余りは 1 だから、3 は偶数ではない。前問の含意が真だったことと矛盾しない。含意だけから結論を取り出すには、前提が真であるという証明も必要になる。

### Lean での証明

```lean
example : ¬ Even (3 : ℤ) := by
  rw [Int.even_iff]
  norm_num
```

</details>

## 第3問　含意を選言で表す

命題 P → Q が偽なのは P が真かつ Q が偽のときだけです。¬ P ∨ Q が偽となるのも同じ場合です。今回は真理値表ではなく、順方向は P の真偽、逆方向は選言の分解で証明します。

```lean
example (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
P が偽なら ¬P が成り立ち、真なら含意によって Q が従います。逆に ¬P または Q のもとで P を仮定すると、前者は矛盾し、後者からはすぐに Q を得ます。

### Lean での証明

```lean
example (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  constructor
  intro h
  by_cases hp : P
  right
  apply h
  exact hp
  left
  exact hp
  intro h hp
  rcases h with hnp | hq
  exfalso
  apply hnp
  exact hp
  exact hq
```

</details>

## 第4問　含意の否定を導く

含意の否定は「P が成り立ち、Q が成り立たない」です。前問の含意と選言の同値、第2ワールドで証明した De Morgan の法則、二重否定の除去を順に使います。

```lean
example (P Q : Prop) : ¬ (P → Q) ↔ (P ∧ ¬ Q) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
含意を ¬P または Q と書き換える。これを否定すると De Morgan の法則で ¬¬P かつ ¬Q となる。古典論理で二重否定を取り除けば P かつ ¬Q を得る。各変形は同値である。

### Lean での証明

```lean
example (P Q : Prop) : ¬ (P → Q) ↔ (P ∧ ¬ Q) := by
  rw [TextII.impAsOr P Q]
  rw [TextII.deMorganOr (¬ P) Q]
  rw [Classical.not_not]
```

</details>

## 第5問　元の命題と対偶の同値

P → Q の逆は Q → P、裏は ¬ P → ¬ Q、対偶は ¬ Q → ¬ P です。元と対偶は同値です。順方向では P から Q を得て矛盾を示し、逆方向は背理法を使います。

```lean
example (P Q : Prop) : (P → Q) ↔ (¬ Q → ¬ P) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
順方向は古典論理なしで証明できます。逆方向では任意の命題 Q に対する古典的背理法を使いました。`exfalso` と異なり、`by_contra` は結論の否定を仮定します。定理 `TextII.contraIff` を後で使います。

### Lean での証明

```lean
example (P Q : Prop) : (P → Q) ↔ (¬ Q → ¬ P) := by
  constructor
  intro h hnq hp
  apply hnq
  apply h
  exact hp
  intro h hp
  by_contra hnq
  apply h hnq
  exact hp
```

</details>

## 第6問　反例：逆は真とは限らない

4の倍数ならば偶数ですが、その逆は一般に偽です。n = 2 は偶数なのに4の倍数ではありません。裏も同じ反例で偽になります。

```lean
example : ¬ (∀ n : ℤ, Even n → 4 ∣ n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2 = 1 + 1 なので 2 は偶数です。一方、2 を 4 で割った余りは 2 です。前提が真で結論が偽になる整数が一つあるので、すべての偶数が 4 の倍数だとは言えません。

### Lean での証明

```lean
example : ¬ (∀ n : ℤ, Even n → 4 ∣ n) := by
  intro h
  have he : Even (2 : ℤ) := ⟨1, rfl⟩
  have h4 : (4 : ℤ) ∣ 2 := h 2 he
  norm_num at h4
```

</details>

## 第7問　必要条件と十分条件：4の倍数ならば偶数

P → Q がすべての対象について成り立つとき、P は Q の十分条件、Q は P の必要条件です。4の倍数であることは偶数であるための十分条件です。n = 4k と書き、n = 2(2k) を示しましょう。

```lean
example : ∀ n : ℤ, 4 ∣ n → Even n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
偶数であることは4の倍数であるための必要条件です。`even_iff_two_dvd` は偶数の定義 n = k + k と2の倍数という表現を結び付けます。この証明を `TextII.evenOfFour` として利用します。

### Lean での証明

```lean
example : ∀ n : ℤ, 4 ∣ n → Even n := by
  intro n h
  rcases h with ⟨k, hk⟩
  rw [even_iff_two_dvd]
  use 2 * k
  rw [hk]
  ring
```

</details>

## 第8問　同値から順方向を取り出す

同値 h : P ↔ Q から `h.mp : P → Q` を取り出せます。`.mp` は tactic ではなく証明の項を作る記法です。

```lean
example (P Q : Prop) (h : P ↔ Q) (hp : P) : Q := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`apply h.mp` は Q を示すために P を示せばよい、という逆向きのゴール操作です。含意そのものは P → Q であり、向きは変わりません。

### Lean での証明

```lean
example (P Q : Prop) (h : P ↔ Q) (hp : P) : Q := by
  apply h.mp
  exact hp
```

</details>

## 第9問　同値から逆方向を取り出す

今度は h : P ↔ Q から `h.mpr : Q → P` を取り出します。左から右は `mp`、右から左は `mpr` です。

```lean
example (P Q : Prop) (h : P ↔ Q) (hq : Q) : P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
P と Q が同値という仮定には、P から Q と Q から P の二つの向きがある。今分かっているのは Q なので、後者の含意 `h.mpr` を Q の証明に適用して P を得る。

### Lean での証明

```lean
example (P Q : Prop) (h : P ↔ Q) (hq : Q) : P := by
  apply h.mpr
  exact hq
```

</details>

## 第10問　同値と双方向の含意

同値 P ↔ Q は、P → Q と Q → P の両方が成り立つことです。両方偽でも同値は真になります。ここでは結合記号と論理式全体の同値性を区別しますが、Leanでは任意の P,Q について ↔ を証明します。

```lean
example (P Q : Prop) : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
P と Q が同値なら、一方をもう一方に移す二つの含意が得られます。逆にこの二つがそろえば、同値の定義をちょうど満たします。どちらが真であるかを決める必要はありません。

### Lean での証明

```lean
example (P Q : Prop) : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  constructor
  intro h
  constructor
  exact h.mp
  exact h.mpr
  intro h
  rcases h with ⟨hpq, hqp⟩
  exact ⟨hpq, hqp⟩
```

</details>

## 第11問　対偶の定理を具体的な整数に使う

既に証明した `TextII.contraIff` と `TextII.evenOfFour` を組み合わせます。偶数でなければ4の倍数でない、という命題は4の倍数ならば偶数であるという命題の対偶です。

```lean
example (n : ℤ) : ¬ Even n → ¬ (4 ∣ n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
n が 4 の倍数なら n = 4k = 2(2k) と書けるので偶数である。この含意の対偶を取ると、n が偶数でなければ 4 の倍数ではないという所望の命題を得る。

### Lean での証明

```lean
example (n : ℤ) : ¬ Even n → ¬ (4 ∣ n) := by
  apply (TextII.contraIff (4 ∣ n) (Even n)).mp
  exact TextII.evenOfFour n
```

</details>

## 第12問　逆を対偶で証明する

「n が偶数なら n² は偶数」の逆は真でしょうか。今回は逆の対偶「n が偶数でなければ n² も偶数でない」を示します。整数について偶数でないことは奇数であることと同値です。

```lean
example (n : ℤ) : Even (n ^ 2) → Even n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
n が奇数なら n = 2k+1 と書け、平方は 2(2k²+2k)+1 で奇数です。したがって平方が偶数なら元の整数も偶数です。対偶を使うと、偶数性についての逆向きの推論ができます。

### Lean での証明

```lean
example (n : ℤ) : Even (n ^ 2) → Even n := by
  apply (TextII.contraIff (Even (n ^ 2)) (Even n)).mpr
  rw [Int.not_even_iff_odd, Int.not_even_iff_odd]
  intro h
  rcases h with ⟨k, hk⟩
  use 2 * k ^ 2 + 2 * k
  rw [hk]
  ring
```

</details>

## 第13問　元の命題の対偶

今度は元の命題「n が偶数なら n² は偶数」の対偶です。第12問では逆の対偶を示しましたが、本問では元の命題を示します。二つを混同しないようにしましょう。

```lean
example (n : ℤ) : ¬ Even (n ^ 2) → ¬ Even n := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
もし n が偶数なら、n = 2k と書けるので n² = 4k² も偶数です。これは平方が偶数でないという仮定に反するため、n も偶数ではありません。

### Lean での証明

```lean
example (n : ℤ) : ¬ Even (n ^ 2) → ¬ Even n := by
  apply (TextII.contraIff (Even n) (Even (n ^ 2))).mp
  rw [even_iff_two_dvd, even_iff_two_dvd]
  intro h
  rcases h with ⟨k, hk⟩
  use 2 * k ^ 2
  rw [hk]
  ring
```

</details>

## 第14問　十分条件の証明

n が4の倍数であることは、n² が4の倍数となるための十分条件でしょうか。十分性を示すため、条件を仮定して結論を導きます。

```lean
example (n : ℤ) : 4 ∣ n → 4 ∣ n ^ 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
4 が n を割り切るなら整数 k があって n = 4k です。両辺を二乗すれば n² = 4(4k²) と書けます。よって 4 は n² も割り切ります。

### Lean での証明

```lean
example (n : ℤ) : 4 ∣ n → 4 ∣ n ^ 2 := by
  intro h
  rcases h with ⟨k, hk⟩
  use 4 * k ^ 2
  rw [hk]
  ring
```

</details>

## 第15問　必要条件ではない

必要性を確かめるには、矢印を逆にして考えます。n = 2 のとき n² = 4 ですが n は4の倍数ではありません。

```lean
example : ¬ (∀ n : ℤ, 4 ∣ n ^ 2 → 4 ∣ n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
n = 2 とすると n² = 4 は 4 で割り切れますが、2 は 4 で割り切れません。「すべての整数で成立する」という主張を否定するには、これ一つで十分です。

### Lean での証明

```lean
example : ¬ (∀ n : ℤ, 4 ∣ n ^ 2 → 4 ∣ n) := by
  intro h
  have hs : (4 : ℤ) ∣ (2 : ℤ) ^ 2 := ⟨1, rfl⟩
  have h4 : (4 : ℤ) ∣ 2 := h 2 hs
  norm_num at h4
```

</details>

## 第16問　必要十分条件

今度は n が偶数であることが n² が4の倍数であるための必要十分条件となることを示します。順方向は具体的な証人、逆方向は二つの証明済みの定理を組み合わせます。

```lean
example (n : ℤ) : Even n ↔ 4 ∣ n ^ 2 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
n = 2k なら n² = 4k² です。逆に n² が 4 の倍数ならそれは偶数です。平方が偶数なら元も偶数であることを使い、両方向が示せました。

逆方向の推論は `4 ∣ n² → Even (n²) → Even n` です。`apply` でこの流れを逆にたどりました。偶数であることは必要条件でも十分条件でもあります。

### Lean での証明

```lean
example (n : ℤ) : Even n ↔ 4 ∣ n ^ 2 := by
  constructor
  intro h
  rw [even_iff_two_dvd] at h
  rcases h with ⟨k, hk⟩
  use k ^ 2
  rw [hk]
  ring
  intro h
  apply TextII.evenOfSquare n
  apply TextII.evenOfFour (n ^ 2)
  exact h
```

</details>

## 第17問　偽の仮定から何が言えるか

P を「2は奇数」、Q を「3は偶数」とします。P → Q、Q、¬ P ∨ Q の真偽を先に考えましょう。P → Q が真だから Q が真、という推論には何が欠けているでしょうか。Leanでは含意と結論の否定を同時に証明します。

```lean
example : (Odd (2 : ℤ) → Even (3 : ℤ)) ∧ ¬ Even (3 : ℤ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
2 が奇数だという前提は偽なので、含意全体は真です。一方、3 が偶数だという結論は偽です。含意を使って結論を導くには、前提そのものの証明も必要です。

### Lean での証明

```lean
example : (Odd (2 : ℤ) → Even (3 : ℤ)) ∧ ¬ Even (3 : ℤ) := by
  constructor
  rw [TextII.impAsOr]
  left
  rw [Int.odd_iff]
  norm_num
  rw [Int.even_iff]
  norm_num
```

</details>
