import Game.Topics.Propositions

World "Propositions"
Level 9
Title "自由変数yと束縛変数x"

Introduction "
`HasGreater (y : ℝ) : Prop := ∃ x : ℝ, x > y` と定義します。
この定義の右辺では x が `∃` に束縛され、y は自由に現れます（定義全体では引数 y として宣言済みです）。今回は y がすでに文脈にあるので、それより大きい実数を一つ選びます。
具体的な数を全員に共通して選ぶ必要はありません。y に応じた証人を選べます。
"

/-- 自由変数yと束縛変数x。 -/
Statement (y : ℝ) : HasGreater y := by
  Hint "「より大きい数がある」とは、どんな数を一つ見つければよいという意味でしょうか。定義を開きます。"
  Hint (hidden := true) "入力例　`unfold HasGreater`"
  unfold HasGreater
  Hint "どんな実数 `{y}` から出発しても、それより大きい数を作るには何を足せばよいでしょうか。"
  Hint (hidden := true) "入力例　`use {y} + 1`"
  use y + 1
  Hint "両辺から y を引けば、1 が正であることに帰着します。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTactic use linarith
NewDefinition HasGreater

Conclusion "
### 証明を振り返る
任意の実数 y に対し x = y + 1 とすれば、x > y です。よってそのような x が存在します。
`use` は存在の証人を選びます。`linarith` は線形な等式・不等式の計算から結論を示します。y が自由に現れる部分式と、y を引数として宣言した命題を区別しましょう。
"
