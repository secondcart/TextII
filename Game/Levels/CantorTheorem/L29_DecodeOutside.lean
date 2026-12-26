import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 29
Title "復号写像は使われていない符号をどう扱うか"

Introduction "
ここからは矢印を逆にします。`i : Set α → α` で各部分集合に符号を付け、符号から元の集合を読み取ろうとします。どの集合にも割り当てていない符号 `x` を受け取ったら、どうすればよいでしょうか。

`TextII.cantorDecode i` は、`i S = x` となる `S` があれば一つ選び、なければ `∅` を返します。まず原像がない側の動作を調べます。
"

/-- 復号写像は使われていない符号をどう扱うか。 -/
Statement {α : Type*} (i : Set α → α) (x : α) (hx : ¬ ∃ S : Set α, i S = x) : TextII.cantorDecode i x = ∅ := by
  Hint "復号写像を展開して、分岐でどの存在命題が問われているか読みましょう。"
  Hint (hidden := true) "入力例　`unfold TextII.cantorDecode`"
  unfold TextII.cantorDecode
  Hint "{hx} は分岐の条件を否定しています。証明を使う `if` の偽の側を選ぶ補題で書き換えます。"
  Hint (hidden := true) "入力例　`rw [dite_eq_right {hx}]`"
  rw [dite_eq_right hx]

NewDefinition TextII.cantorDecode
NewTheorem TextII.cantorBoolDiagonalNeBoth

Conclusion "
### 証明を振り返る
`hx` が原像の存在を否定するので、復号結果は `∅` です。使われていない符号にも値を定めると、`α` 全体で使える写像になります。

一般の `i` では原像の有無を計算できるとは限りません。復号写像の定義では、存在するかどうかの分岐に古典論理の排中律を使っています。今回の仮定 `hx` で、その分岐のどちらに進むかが決まります。
"
