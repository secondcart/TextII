# 第1回　命題と真理値

[学習ルート](curriculum.md)　｜　[教材トップ](../README.md)

全16問。真偽を問える式と、変数を代入して命題を作る式を区別することが目標です。各問の解答は必要なときだけ開いてください。

## 第1問　真な命題：2 + 3 = 5

### 命題と証明
数学では、対象や意味が定まった、真偽を問える主張を命題といいます。古典数学では命題の真偽が定まることと、その真偽を私たちが知っていることを区別します。
Leanの `Prop` は命題の型です。`(2 : ℕ) + 3 = 5` は自然数の等式という命題であり、ゴールの右側に表示されています。`(2 : ℕ)` は2を自然数として扱う指定です。
前作で使った `norm_num` で数値計算を確かめましょう。`rfl` は、両辺が定義上同じ等号を証明します。今回の自然数の等式は `rfl` でも証明できます。否定 `¬ P` は `P → False` の意味です。

```lean
example : (2 : ℕ) + 3 = 5 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
2に3を加えると5なので、等式は成立します。
`norm_num` はこの計算を証明として組み立てます。命題を書くことと、その命題の証明を与えることは別の操作です。
`True : Prop` は特定の真な命題、`False : Prop` は特定の偽な命題です。真な命題がすべて文字どおり `True` という式になるわけではありません。

### Lean での証明

```lean
example : (2 : ℕ) + 3 = 5 := by
  norm_num
```

</details>

## 第2問　偽な命題：7は偶数ではない

`Even (7 : ℤ)` は7が偶数であるという命題です。偽であっても命題です。Leanでその偽性を示すには、否定 `¬ Even (7 : ℤ)` を証明します。
`¬ P` は `P → False` の意味です。整数の偶数性は、ある整数 `k` について `7 = k + k` となることです。仮定からその整数を取り出し、矛盾を導きましょう。

```lean
example : ¬ Even (7 : ℤ) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
7が偶数だとすると整数 k があり、7 = k + k = 2k です。しかし7は2で割り切れません。矛盾です。
`intro` は否定の仮定を導入し、`rcases` は存在の証人と条件を取り出し、`omega` は整数の線形算術で不可能性を確認しました。証明できないから偽なのではなく、否定を証明したので偽と分かります。

### Lean での証明

```lean
example : ¬ Even (7 : ℤ) := by
  intro h
  rcases h with ⟨k, hk⟩
  omega
```

</details>

## 第3問　PropとBoolを区別する

### 命題と計算結果
`2 + 3 = 5` は `Prop` の命題です。`true` と `false` は `Bool` 型のデータです。大文字の `True`、`False` とは異なります。
判定可能な命題 P に対し、式 `decide P : Bool` は真偽の判定結果を返します。すべての命題に実行可能な判定方法があるわけではありません。
ここでは二つの判定結果を等式として確認します。ゴール全体は `∧` で結ばれた命題です。タクティクの `decide` は、判定可能なゴールが真と計算できる場合に証明を作ります。式の `decide P` と役割を区別してください。

```lean
example : decide ((2 : ℕ) + 3 = 5) = true ∧
    decide ((2 : ℕ) + 3 = 6) = false := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
`2 + 3 = 5` は真、`2 + 3 = 6` は偽です。それぞれの判定結果は `true` と `false` になります。
紙で考える課題：`True`、`false`、`2 + 3 = 5`、`decide ((2 : ℕ) + 3 = 5)` の型を区別してください。順に `Prop`、`Bool`、`Prop`、`Bool` です。最後の式は証明そのものではありません。

### Lean での証明

```lean
example : decide ((2 : ℕ) + 3 = 5) = true ∧
    decide ((2 : ℕ) + 3 = 6) = false := by
  constructor
  decide
  decide
```

</details>

## 第4問　反例：「すべての素数は奇数である」を否定する

素数は1より大きく、正の約数が1と自分自身だけの自然数です。2は素数ですが奇数ではありません。
`Nat.Prime n` は n が素数、`Odd n` は n が奇数という命題です。自然数の奇数は `n = 2 * k + 1`（k は自然数）と表せます。
全称命題の偽性は、一つの反例で示せます。今回は2を使いましょう。`Nat.prime_two` は2の素数性を証明する既知の定理です。

```lean
example : ¬ (∀ n : ℕ, Nat.Prime n → Odd n) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
すべての素数が奇数だと仮定すると、素数2も奇数になるはずです。しかし2は偶数であり奇数ではありません。よって元の全称命題は偽です。
`h 2 hp` は、全称命題の対象を2に指定して、含意の仮定である素数性の証明を渡す操作です。`have` は得た証明に名前を付けます。

### Lean での証明

```lean
example : ¬ (∀ n : ℕ, Nat.Prime n → Odd n) := by
  intro h
  have hp : Nat.Prime 2 := by exact Nat.prime_two
  have ho : Odd (2 : ℕ) := h 2 hp
  rcases ho with ⟨k, hk⟩
  omega
```

</details>

## 第5問　命題関数に値を代入する

### 命題関数
`SquareNonnegative : ℝ → Prop` は実数を受け取り、命題を返す関数です。定義は `def SquareNonnegative (x : ℝ) : Prop := 0 ≤ x ^ 2` です。
関数そのものと、その値 `SquareNonnegative (-3) : Prop` を区別します。今回は -3 を指定した命題を証明します。`unfold` で定義を開くと、通常の不等式になります。

```lean
example : SquareNonnegative (-3) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
-3を代入すると 0 ≤ (-3)² = 9 です。したがって命題は真です。
関数は `ℝ → Prop`、値を入れた結果は `Prop` です。`unfold` はその命題が何を要求しているかを明らかにする操作です。

### Lean での証明

```lean
example : SquareNonnegative (-3) := by
  unfold SquareNonnegative
  norm_num
```

</details>

## 第6問　同じ命題関数でも真偽は変わる

`SquareGreaterThanOne (x : ℝ) : Prop` は `x ^ 2 > 1` と定義されています。3を入れると真ですが、1を入れると偽です。
変数の値をまだ指定していない式に、単独の真偽を割り当てることはできません。今回は二つの入力に対する主張を `∧` でつないでいます。

```lean
example : SquareGreaterThanOne 3 ∧ ¬ SquareGreaterThanOne 1 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
3² = 9 > 1 ですが、1² = 1 なので 1² > 1 は偽です。
命題関数は入力ごとに命題を返します。ある入力で真であることから、すべての入力で真だとは言えません。

### Lean での証明

```lean
example : SquareGreaterThanOne 3 ∧ ¬ SquareGreaterThanOne 1 := by
  constructor
  unfold SquareGreaterThanOne
  norm_num
  unfold SquareGreaterThanOne
  norm_num
```

</details>

## 第7問　実数xを固定した命題

仮定欄に `x : ℝ` が宣言されています。数学で「実数 x を任意に一つ取る」と述べた状況です。
x の値は具体的に分かりませんが、`SquareNonnegative x` はその文脈で `Prop` の式です。x は証明では任意の実数として扱います。定義を開いた後、平方の非負性 `sq_nonneg x` を使えます。

```lean
example (x : ℝ) : SquareNonnegative x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
実数 x を固定すれば平方 x² は0以上です。`sq_nonneg x` はこの事実の証明です。
ここで x はすでに文脈にあるので `intro x` は不要です。証明全体は任意の実数について成り立つ形に一般化されています。

### Lean での証明

```lean
example (x : ℝ) : SquareNonnegative x := by
  unfold SquareNonnegative
  exact sq_nonneg x
```

</details>

## 第8問　全称量化で変数を束縛する

`∀ x : ℝ, SquareNonnegative x` はすべての実数 x について平方が非負だという命題です。x は `∀` の作用範囲内で束縛されています。
前のレベルでは変数が最初から仮定欄にありました。今回はゴールに `∀` があるので、まず任意の実数を受け取ります。

```lean
example : ∀ x : ℝ, SquareNonnegative x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
任意の実数 x を取ると、平方の非負性から 0 ≤ x² です。x の選び方に特別な条件がないため、全称命題が成立します。
`intro x` は、具体的な値を勝手に選ぶ操作ではありません。

### Lean での証明

```lean
example : ∀ x : ℝ, SquareNonnegative x := by
  intro x
  unfold SquareNonnegative
  exact sq_nonneg x
```

</details>

## 第9問　自由変数yと束縛変数x

`HasGreater (y : ℝ) : Prop := ∃ x : ℝ, x > y` と定義します。
この定義の右辺では x が `∃` に束縛され、y は自由に現れます（定義全体では引数 y として宣言済みです）。今回は y がすでに文脈にあるので、それより大きい実数を一つ選びます。
具体的な数を全員に共通して選ぶ必要はありません。y に応じた証人を選べます。

```lean
example (y : ℝ) : HasGreater y := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
任意の実数 y に対し x = y + 1 とすれば、x > y です。よってそのような x が存在します。
`use` は存在の証人を選びます。`linarith` は線形な等式・不等式の計算から結論を示します。y が自由に現れる部分式と、y を引数として宣言した命題を区別しましょう。

### Lean での証明

```lean
example (y : ℝ) : HasGreater y := by
  unfold HasGreater
  use y + 1
  linarith
```

</details>

## 第10問　束縛変数の名前を変えてもよい

束縛変数の名前が x でも t でも、範囲や使い方が同じなら主張は同じです。このような名前変更をアルファ変換と呼びます。
今回は `↔` の両方向を明示的に証明します。平方の非負性をもう一度証明する必要はありません。各方向の全称仮定を使いましょう。Typewriterでは先頭のゴールから順に解きます。

```lean
example : (∀ x : ℝ, 0 ≤ x ^ 2) ↔
    (∀ t : ℝ, 0 ≤ t ^ 2) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
左の主張が成り立てば、どんな実数 t に対しても、その t を x の位置に入れて 0 ≤ t² が得られます。右から左も同じです。束縛されている文字を変えても、適用できる実数の範囲は変わりません。

### Lean での証明

```lean
example : (∀ x : ℝ, 0 ≤ x ^ 2) ↔
    (∀ t : ℝ, 0 ≤ t ^ 2) := by
  constructor
  intro h
  intro x
  exact h x
  intro h
  intro x
  exact h x
```

</details>

## 第11問　変数捕獲：名前を変えると意味が変わる例

前に扱った `∃ x : ℝ, x > y` では、y は自由に残っています。ここで x を不用意に y に変更すると `∃ y : ℝ, y > y` になります。
後者では左右の y がともに存在量化に束縛され、同じ実数を指します。この誤った名前変更を変数捕獲と呼びます。元の式とは別の主張です。後者が偽であることを証明しましょう。

```lean
example : ¬ (∃ y : ℝ, y > y) := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 証明を振り返る
y より大きい x があるという文で x をうっかり y に変えると、元からあった y まで量化されてしまいます。どんな実数も自分自身より大きくないので、変更後の文は偽です。

### Lean での証明

```lean
example : ¬ (∃ y : ℝ, y > y) := by
  intro h
  rcases h with ⟨y, hy⟩
  linarith
```

</details>

## 第12問　命題変数PとQ

`P Q : Prop` は二つの命題を表す変数の宣言です。`P ∧ Q` は P と Q がともに成り立つという命題、`→` は含意です。
`P` の真偽を具体的に決める必要はありません。連言の証明を受け取れば、その左側の証明を取り出せます。

```lean
example (P Q : Prop) : (P ∧ Q) → P := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
P と Q がともに成り立つなら P は成り立ちます。`h.1` は連言の証明 h から左側の証明を取り出す記法です。`h.2` なら右側です。
P は命題そのものを表す変数であり、h はその連言の証明です。

### Lean での証明

```lean
example (P Q : Prop) : (P ∧ Q) → P := by
  intro h
  exact h.1
```

</details>

## 第13問　命題関数PとQ

今度は `P Q : ℝ → Prop` です。P、Q は実数を受け取って命題を返します。P 単独は命題ではありませんが、`P x : Prop` は文脈 x の下の命題です。
前の問題と証明方法は似ています。ただし連言を作るのは P と Q ではなく `P x` と `Q x` です。

```lean
example (P Q : ℝ → Prop) (x : ℝ) :
    (P x ∧ Q x) → P x := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
実数 x を固定すれば、P x と Q x は命題なので、連言の左側を取り出せます。
`P : Prop` と `P : ℝ → Prop` は異なる型です。`→` は型の間に置けば関数型を、命題の間に置けば含意を表します。`↔` は二つの命題の論理的同値を表す命題です。

### Lean での証明

```lean
example (P Q : ℝ → Prop) (x : ℝ) :
    (P x ∧ Q x) → P x := by
  intro h
  exact h.1
```

</details>

## 第14問　演習：11は素数である

ここから三つは確認演習です。「11は素数である」は真偽が定まる文で、命題です。
自然数の素数性は具体的な数について計算で判定できます。前のレベルで学んだ判定タクティクを思い出してください。紙でも11の正の約数を考えましょう。

```lean
example : Nat.Prime 11 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
11は1より大きく、正の約数は1と11のみなので素数です。`decide` はLeanの素数性の判定手続きから証明を作ります。
紙の課題：`x + 1 = 4` は x の値や量化が指定されていなければ閉じた命題ではありません。例えば実数3を代入すると真、実数2を代入すると偽になります。

### Lean での証明

```lean
example : Nat.Prime 11 := by
  decide
```

</details>

## 第15問　演習：すべての実数で平方＋1は正

すべての実数について、平方に1を加えた数が正であることを証明します。平方が非負であることを利用しましょう。
`nlinarith` は多項式の等式や不等式を扱える自動証明タクティクです。`nlinarith [sq_nonneg x]` の角括弧は追加で用いる証明を指定しています。

```lean
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
任意の実数 x について x² ≥ 0 なので x² + 1 ≥ 1 > 0 です。
紙の課題：`∀ x : ℝ, x ^ 2 > y` では y が自由に残ります。例えば y = -1 なら真、y = 0 なら x = 0 が反例です。y の指定なしでは閉じた命題ではありません。

### Lean での証明

```lean
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by
  intro x
  nlinarith [sq_nonneg x]
```

</details>

## 第16問　演習：平方が9/4になる有理数が存在する

`ℚ` は有理数全体です。条件を満たす有理数を一つ選べば存在命題を証明できます。分数を含むので整数の割り算と混同しないようにしましょう。
今回は `refine ⟨(3 / 2 : ℚ), ?_⟩` で証人を指定し、残る等式を明示的なゴールにします。`?_` はこれから証明する部分です。これは `use` と同じく存在の証人を与える方法ですが、ここでは残った条件を別の手で確かめるために使います。

```lean
example : ∃ x : ℚ, x ^ 2 = 9 / 4 := by
  -- ここから証明
```

<details>
<summary>解説と模範解答を開く</summary>

### 紙の証明
3/2 は整数の比であり有理数です。また (3/2)² = 9/4 なので、条件を満たす有理数が存在します。-3/2 も条件を満たしますが、一つ示せば十分です。
紙の課題：この整数は十分大きい、という文は、指す整数と十分大きいという基準を明確にする必要があります。例えば `1000 ≥ 100` のように具体化すれば真偽を問えます。
このワールドでは命題、命題関数、自由変数、束縛変数を区別しました。

### Lean での証明

```lean
example : ∃ x : ℚ, x ^ 2 = 9 / 4 := by
  refine ⟨(3 / 2 : ℚ), ?_⟩
  norm_num
```

</details>
