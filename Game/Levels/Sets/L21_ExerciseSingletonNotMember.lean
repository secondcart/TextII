import Game.Topics.Sets

World "Sets"
Level 21
Title "一点集合は元ではない"

Introduction "
A の元は数の符号だけです。一点集合の符号は num コンストラクタで作られた対象と異なります。
"

/-- 一点集合は元ではない。 -/
Statement : TextII.Obj.single (TextII.Obj.num 1) ∉ TextII.mixedA := by
  Hint (strict := true) "mixedA にあるのは数の符号だけです。一重に包んだ 1 がどちらの符号とも異なることを確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.mixedA]`"
  simp [TextII.mixedA]

Conclusion "
### 紙の証明
数 1 を表す記号と、数 1 を一点集合に入れた記号は異なります。列挙されたどの元も後者に一致しないため、この一点集合を表す記号は含まれません。
"
