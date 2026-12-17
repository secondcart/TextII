import Game.Topics.Propositions

World "Propositions"
Level 10
Title "束縛変数の名前を変えてもよい"

Introduction "
`A ↔ B` は「`A` と `B` は同値である」という命題です。`A` から `B` が導け、逆に `B` からも `A` が導けるという意味です。

左右の式で、`∀` の直後の文字と、二乗される文字を見比べましょう。束縛関係を保ったまま変数の名前を一斉に変えることをアルファ変換といいます。

今回は `constructor` で同値を二つの向きに分けて、順に証明します。平方が非負であることは、それぞれの向きで仮定として使えます。
"

/-- 束縛変数の名前を変えてもよい。 -/
Statement : (∀ x : ℝ, 0 ≤ x ^ 2) ↔
    (∀ t : ℝ, 0 ≤ t ^ 2) := by
  Hint "二つの全称命題から、それぞれ相手を導けるか示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "片方の「すべての実数について二乗は非負」という主張を受け取ります。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "もう一方の全称命題で、調べたい実数を一つ固定します。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "先ほどの主張はどの実数にも使えます。いま選んだ実数を代入しましょう。"
  Hint (hidden := true) "入力例　`exact {h} {x}`"
  exact h x
  -- 第2手と共通のヒント（変数名はゴールに合わせて表示）
  intro h
  -- 第3手と共通のヒント（変数名はゴールに合わせて表示）
  intro x
  -- 第4手と共通のヒント（変数名はゴールに合わせて表示）
  exact h x

NewTheorem Iff.rfl

Conclusion "
### 証明を振り返る
左の主張を仮定し、任意の実数 `t` を取ります。左の `x` にこの `t` を代入すると `0 ≤ t ^ 2` が得られます。逆向きも、右の `t` に任意の実数 `x` を代入すれば証明できます。

Lean は、束縛変数の名前だけが違う二つの式を同じ式として扱います。つまり、このゴールは Lean にとって `A ↔ A` の形です。同値の反射律を使うと、最初から `exact Iff.rfl` の一手でも証明できます。
"
