import Game.Topics.Propositions

World "Propositions"
Level 10
Title "束縛変数の名前を変えてもよい"

Introduction "
束縛変数の名前が x でも t でも、範囲や使い方が同じなら主張は同じです。このような名前変更をアルファ変換と呼びます。
今回は `↔` の両方向を明示的に証明します。平方の非負性をもう一度証明する必要はありません。各方向の全称仮定を使いましょう。Typewriterでは先頭のゴールから順に解きます。
"

/-- 束縛変数の名前を変えてもよい。 -/
Statement : (∀ x : ℝ, 0 ≤ x ^ 2) ↔
    (∀ t : ℝ, 0 ≤ t ^ 2) := by
  Hint (strict := true) "二つの全称命題から、それぞれ相手を導けるか示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "片方の「すべての実数について二乗は非負」という主張を受け取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "もう一方の全称命題で、調べたい実数を一つ固定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "先ほどの主張はどの実数にも使えます。いま選んだ実数を代入しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} {x}`"
  exact h x
  -- 第2手と共通のヒント（変数名はゴールに合わせて表示）
  intro h
  -- 第3手と共通のヒント（変数名はゴールに合わせて表示）
  intro x
  -- 第4手と共通のヒント（変数名はゴールに合わせて表示）
  exact h x

Conclusion "
### 証明を振り返る
左の主張が成り立てば、どんな実数 t に対しても、その t を x の位置に入れて 0 ≤ t² が得られます。右から左も同じです。束縛されている文字を変えても、適用できる実数の範囲は変わりません。
"
