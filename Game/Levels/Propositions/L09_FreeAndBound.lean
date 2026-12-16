import Game.Topics.Propositions

World "Propositions"
Level 9
Title "自由変数yと束縛変数x"

Introduction "
`HasGreater (y : ℝ) : Prop := ∃ x : ℝ, x > y` と定義します。
この定義の右辺では x が `∃` に束縛され、y は自由に現れます（定義全体では引数 y として宣言済みです）。今回は y がすでに文脈にあるので、それより大きい実数を一つ選びます。
具体的な数を全員に共通して選ぶ必要はありません。y に応じた証人を選べます。
"

/-- 自由変数yと束縛変数x。表示された命題を証明してください。 -/
Statement (y : ℝ) : HasGreater y := by
  Hint "定義を展開する。"
  Hint (hidden := true) "`unfold HasGreater` で存在命題を表示しましょう。"
  unfold HasGreater
  Hint "y より1だけ大きい数を選びます。 と入力してください。"
  Hint (hidden := true) "y より1だけ大きい数を選びます。`use y + 1` と入力してください。"
  use y + 1
  Hint "残った不等式 y + 1 > y を  で証明します。"
  Hint (hidden := true) "残った不等式 y + 1 > y を `linarith` で証明します。"
  linarith

NewTactic use linarith
NewDefinition HasGreater

Conclusion "
任意の実数 y に対し x = y + 1 とすれば、x > y です。よってそのような x が存在します。
`use` は存在の証人を選びます。`linarith` は線形な等式・不等式の計算から結論を示します。y が自由に現れる部分式と、y を引数として宣言した命題を区別しましょう。
"
