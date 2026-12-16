import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 24
Title "具体例：R(A)=Aとなる場合"

Introduction "
空集合と、空集合だけを含む集合を二つの記号で表します。両方について E の真偽を書き出し、自己所属するものがあるかを調べてください。

ここで示すのは `TextII.BoundedRussellSpec TextII.toyMem true true` です。
"

/-- 具体例：R(A)=Aとなる場合。 -/
Statement : TextII.BoundedRussellSpec TextII.toyMem true true := by
  Hint (strict := true) "任意の対象 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "同値の二方向を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左辺の所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "所属と自己所属の否定を組み合わせます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hx}, TextII.toyNoSelf {x}⟩`"
  exact ⟨hx, TextII.toyNoSelf x⟩
  Hint (strict := true) "逆方向では連言を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "目標は `TextII.toyMem {x} true` です。第一成分が必要な所属です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}.1`"
  exact hx.1

NewTheorem TextII.toyNoSelf

Conclusion "
### 証明を振り返る
true の唯一の元 false は自分自身に属しません。絞り込みで取り除かれる元がないため、R(A) は A と同じ対象になります。
"
