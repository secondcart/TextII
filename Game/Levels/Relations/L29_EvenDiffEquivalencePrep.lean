import Game.Topics.Relations

World "Relations"
Level 29
Title "総仕上げ：三つの性質を組み合わせる"

Introduction "
差が偶数となる関係で証明した三つの定理を再利用します。この三つの性質を備えた関係を、次回は同値関係として学びます。
"

/-- 総仕上げ：三つの性質を組み合わせる。 -/
Statement : TextII.RelRefl TextII.evenDiff ∧ TextII.RelSymm TextII.evenDiff ∧ TextII.RelTrans TextII.evenDiff := by
  Hint (strict := true) "まず反射性と残りの二条件に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "差が 0 のときは偶数です。この事実から得た反射性の補題を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.evenDiffRefl`"
  exact TextII.evenDiffRefl
  Hint (strict := true) "対称性と推移性を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "向きを逆にすると差の符号だけが変わるので、対称性の補題が使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.evenDiffSymm`"
  exact TextII.evenDiffSymm
  Hint (strict := true) "二つの偶数の差を足すと両端の差になるので、推移性を示した補題を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.evenDiffTrans`"
  exact TextII.evenDiffTrans

Conclusion "
### 証明を振り返る
自分との差は 0、向きを逆にした差は元の差の符号を変えた数、両端の差は隣り合う二つの差の和です。どの操作でも偶数性が保たれるので同値関係になります。
"
