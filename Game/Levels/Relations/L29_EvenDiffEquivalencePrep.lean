import Game.Topics.Relations

World "Relations"
Level 29
Title "総仕上げ：三つの性質を組み合わせる"

Introduction "
差が偶数となる関係について、反射性・対称性・推移性を組み合わせます。第23・24・26問で得た定理を使いましょう。第11回では、この三つを備えた関係を同値関係と呼びます。
"

/-- 総仕上げ：三つの性質を組み合わせる。 -/
Statement : TextII.RelRefl TextII.evenDiff ∧ TextII.RelSymm TextII.evenDiff ∧ TextII.RelTrans TextII.evenDiff := by
  Hint "まず反射性と残りの二条件に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "差が 0 のときは偶数です。この事実から得た反射性の補題を使います。"
  Hint (hidden := true) "入力例　`exact TextII.evenDiffRefl`"
  exact TextII.evenDiffRefl
  Hint "対称性と推移性を分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "向きを逆にすると差の符号だけが変わるので、対称性の補題が使えます。"
  Hint (hidden := true) "入力例　`exact TextII.evenDiffSymm`"
  exact TextII.evenDiffSymm
  Hint "二つの偶数の差を足すと両端の差になるので、推移性を示した補題を選びます。"
  Hint (hidden := true) "入力例　`exact TextII.evenDiffTrans`"
  exact TextII.evenDiffTrans

Conclusion "
### 証明を振り返る
自分との差は 0、向きを逆にした差は元の差の符号を変えた数、両端の差は隣り合う二つの差の和です。どの操作でも偶数性が保たれるので同値関係になります。
"
