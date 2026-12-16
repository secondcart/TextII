import Game.Topics.Propositions

World "Propositions"
Level 10
Title "束縛変数の名前を変えてもよい"

Introduction "
束縛変数の名前が x でも t でも、範囲や使い方が同じなら主張は同じです。このような名前変更をアルファ変換と呼びます。
今回は `↔` の両方向を明示的に証明します。平方の非負性をもう一度証明する必要はありません。各方向の全称仮定を使いましょう。Typewriterでは先頭のゴールから順に解きます。
"

/-- 束縛変数の名前を変えてもよい。表示された命題を証明してください。 -/
Statement : (∀ x : ℝ, 0 ≤ x ^ 2) ↔
    (∀ t : ℝ, 0 ≤ t ^ 2) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向の含意に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "左側の全称命題を `intro h` で仮定します。"
  intro h
  Hint "右側を示すため、 で任意の実数 t を取ります。"
  Hint (hidden := true) "右側を示すため、`intro t` で任意の実数 t を取ります。"
  intro t
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {h} {t}` で左側の仮定を t に適用します。"
  exact h t
  Hint "逆方向です。 で右側の命題を仮定します。"
  Hint (hidden := true) "逆方向です。`intro h` で右側の命題を仮定します。"
  intro h
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x` で任意の実数 x を取ります。"
  intro x
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {h} {x}` で右側の仮定を x に適用します。"
  exact h x



Conclusion "
左側が成り立つとすれば任意の t に対して非負性が得られます。逆も同様です。
これは束縛変数の名前だけが異なる例で、Leanでは両側は定義上同じ命題です。あえて二方向を示して、全称仮定をどのように使うか確認しました。自由変数を巻き込まない名前変更であることが重要です。
"
