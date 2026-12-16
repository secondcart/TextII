import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 23
Title "具体例：二つの対象に自己所属はない"

Introduction "
空集合と、空集合だけを含む集合を二つの記号で表します。両方について E の真偽を書き出し、自己所属するものがあるかを調べてください。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。
"

/-- 具体例：二つの対象に自己所属はない。 -/
Statement (x : Bool) : ¬ TextII.toyMem x x := by
  Hint (strict := true) "false と true の場合に分け、定義と Bool の等号を簡約します。"
  Hint (hidden := true) (strict := true) "入力例　`cases {x} <;> simp [TextII.toyMem]`"
  cases x <;> simp [TextII.toyMem]

Conclusion "
### 証明を振り返る
所属には左が false で右が true という条件が要ります。同じ値が両方を満たすことはないので、どちらの対象にも自己所属はありません。
"
