import Game.Topics.CantorTheorem

open Set

universe cantorU
open scoped Classical

World "CantorTheorem"
Level 29
Title "復号写像：原像がない場合"

Introduction "
冪集合から元の集合へ単射があると仮定します。符号を元の部分集合に戻す操作が作れれば、禁止されている全射が得られます。

式を整理して `(if h : ∃ S, i S = x then Classical.choose h else ∅) = ∅` という形で考えてみましょう。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 復号写像：原像がない場合。 -/
Statement {α : Type*} (i : Set α → α) (x : α) (hx : ¬ ∃ S : Set α, i S = x) : TextII.cantorDecode i x = ∅ := by
  Hint (strict := true) "復号写像の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.cantorDecode`"
  unfold TextII.cantorDecode
  Hint (strict := true) "原像が存在しないので条件分岐の偽側を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rw [dite_eq_right {hx}]`"
  rw [dite_eq_right hx]

NewDefinition TextII.cantorDecode
NewTheorem TextII.cantorDecodeOutside

Conclusion "
### 証明を振り返る
集合を表す符号として使われていない入力には空集合を返します。これで復号写像の値が入力の全域で定まります。
"
