# 模範解答（制作者用）

各行はTypewriterで先頭から実行する想定です。実機ビルドは未実施です。

## 1. 真な命題：2 + 3 = 5

```lean
example : (2 : ℕ) + 3 = 5 := by
  norm_num
```

### 紙の証明
2に3を加えると5なので、等式は成立します。
`norm_num` はこの計算を証明として組み立てます。命題を書くことと、その命題の証明を与えることは別の操作です。
`True : Prop` は特定の真な命題、`False : Prop` は特定の偽な命題です。真な命題がすべて文字どおり `True` という式になるわけではありません。

## 2. 偽な命題：7は偶数ではない

```lean
example : ¬ Even (7 : ℤ) := by
  intro h
  rcases h with ⟨k, hk⟩
  omega
```

7が偶数だとすると整数 k があり、7 = k + k = 2k です。しかし7は2で割り切れません。矛盾です。
`intro` は否定の仮定を導入し、`rcases` は存在の証人と条件を取り出し、`omega` は整数の線形算術で不可能性を確認しました。証明できないから偽なのではなく、否定を証明したので偽と分かります。

## 3. PropとBoolを区別する

```lean
example : decide ((2 : ℕ) + 3 = 5) = true ∧
    decide ((2 : ℕ) + 3 = 6) = false := by
  constructor
  decide
  decide
```

`2 + 3 = 5` は真、`2 + 3 = 6` は偽です。それぞれの判定結果は `true` と `false` になります。
紙で考える課題：`True`、`false`、`2 + 3 = 5`、`decide ((2 : ℕ) + 3 = 5)` の型を区別してください。順に `Prop`、`Bool`、`Prop`、`Bool` です。最後の式は証明そのものではありません。

## 4. 反例：「すべての素数は奇数である」を否定する

```lean
example : ¬ (∀ n : ℕ, Nat.Prime n → Odd n) := by
  intro h
  have hp : Nat.Prime 2 := by exact Nat.prime_two
  have ho : Odd (2 : ℕ) := h 2 hp
  rcases ho with ⟨k, hk⟩
  omega
```

すべての素数が奇数だと仮定すると、素数2も奇数になるはずです。しかし2は偶数であり奇数ではありません。よって元の全称命題は偽です。
`h 2 hp` は、全称命題の対象を2に指定して、含意の仮定である素数性の証明を渡す操作です。`have` は得た証明に名前を付けます。

## 5. 命題関数に値を代入する

```lean
example : SquareNonnegative (-3) := by
  unfold SquareNonnegative
  norm_num
```

-3を代入すると 0 ≤ (-3)² = 9 です。したがって命題は真です。
関数は `ℝ → Prop`、値を入れた結果は `Prop` です。`unfold` はその命題が何を要求しているかを明らかにする操作です。

## 6. 同じ命題関数でも真偽は変わる

```lean
example : SquareGreaterThanOne 3 ∧ ¬ SquareGreaterThanOne 1 := by
  constructor
  unfold SquareGreaterThanOne
  norm_num
  unfold SquareGreaterThanOne
  norm_num
```

3² = 9 > 1 ですが、1² = 1 なので 1² > 1 は偽です。
命題関数は入力ごとに命題を返します。ある入力で真であることから、すべての入力で真だとは言えません。

## 7. 実数xを固定した命題

```lean
example (x : ℝ) : SquareNonnegative x := by
  unfold SquareNonnegative
  exact sq_nonneg x
```

実数 x を固定すれば平方 x² は0以上です。`sq_nonneg x` はこの事実の証明です。
ここで x はすでに文脈にあるので `intro x` は不要です。証明全体は任意の実数について成り立つ形に一般化されています。

## 8. 全称量化で変数を束縛する

```lean
example : ∀ x : ℝ, SquareNonnegative x := by
  intro x
  unfold SquareNonnegative
  exact sq_nonneg x
```

任意の実数 x を取ると、平方の非負性から 0 ≤ x² です。x の選び方に特別な条件がないため、全称命題が成立します。
`intro x` は、具体的な値を勝手に選ぶ操作ではありません。

## 9. 自由変数yと束縛変数x

```lean
example (y : ℝ) : HasGreater y := by
  unfold HasGreater
  use y + 1
  linarith
```

任意の実数 y に対し x = y + 1 とすれば、x > y です。よってそのような x が存在します。
`use` は存在の証人を選びます。`linarith` は線形な等式・不等式の計算から結論を示します。y が自由に現れる部分式と、y を引数として宣言した命題を区別しましょう。

## 10. 束縛変数の名前を変えてもよい

```lean
example : (∀ x : ℝ, 0 ≤ x ^ 2) ↔
    (∀ t : ℝ, 0 ≤ t ^ 2) := by
  constructor
  intro h
  intro t
  exact h t
  intro h
  intro x
  exact h x
```

左側が成り立つとすれば任意の t に対して非負性が得られます。逆も同様です。
これは束縛変数の名前だけが異なる例で、Leanでは両側は定義上同じ命題です。あえて二方向を示して、全称仮定をどのように使うか確認しました。自由変数を巻き込まない名前変更であることが重要です。

## 11. 変数捕獲：名前を変えると意味が変わる例

```lean
example : ¬ (∃ y : ℝ, y > y) := by
  intro h
  rcases h with ⟨y, hy⟩
  linarith
```

どんな実数も自分自身より大きくはありません。したがってこの存在命題は偽です。
安全な名前変更の例は `∃ z : ℝ, z > y` です。元から自由だった y をそのまま残しています。名前を変える際は、変数がどの量化記号に束縛されるかを確認しましょう。

## 12. 命題変数PとQ

```lean
example (P Q : Prop) : (P ∧ Q) → P := by
  intro h
  exact h.1
```

P と Q がともに成り立つなら P は成り立ちます。`h.1` は連言の証明 h から左側の証明を取り出す記法です。`h.2` なら右側です。
P は命題そのものを表す変数であり、h はその連言の証明です。

## 13. 命題関数PとQ

```lean
example (P Q : ℝ → Prop) (x : ℝ) :
    (P x ∧ Q x) → P x := by
  intro h
  exact h.1
```

実数 x を固定すれば、P x と Q x は命題なので、連言の左側を取り出せます。
`P : Prop` と `P : ℝ → Prop` は異なる型です。`→` は型の間に置けば関数型を、命題の間に置けば含意を表します。`↔` は二つの命題の論理的同値を表す命題です。

## 14. 演習：11は素数である

```lean
example : Nat.Prime 11 := by
  decide
```

11は1より大きく、正の約数は1と11のみなので素数です。`decide` はLeanの素数性の判定手続きから証明を作ります。
紙の課題：`x + 1 = 4` は x の値や量化が指定されていなければ閉じた命題ではありません。例えば実数3を代入すると真、実数2を代入すると偽になります。

## 15. 演習：すべての実数で平方＋1は正

```lean
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by
  intro x
  nlinarith [sq_nonneg x]
```

任意の実数 x について x² ≥ 0 なので x² + 1 ≥ 1 > 0 です。
紙の課題：`∀ x : ℝ, x ^ 2 > y` では y が自由に残ります。例えば y = -1 なら真、y = 0 なら x = 0 が反例です。y の指定なしでは閉じた命題ではありません。

## 16. 演習：平方が9/4になる有理数が存在する

```lean
example : ∃ x : ℚ, x ^ 2 = 9 / 4 := by
  refine ⟨(3 / 2 : ℚ), ?_⟩
  norm_num
```

3/2 は整数の比であり有理数です。また (3/2)² = 9/4 なので、条件を満たす有理数が存在します。-3/2 も条件を満たしますが、一つ示せば十分です。
紙の課題：この整数は十分大きい、という文は、指す整数と十分大きいという基準を明確にする必要があります。例えば `1000 ≥ 100` のように具体化すれば真偽を問えます。
このワールドでは命題、命題関数、自由変数、束縛変数を区別しました。
