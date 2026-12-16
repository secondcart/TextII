import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 52
Title "分母固定の集合は可算"

Introduction "
正の分母を一つ固定すると、分子は整数を順に並べれば尽くせます。分母の番号と分子の番号を合わせれば有理数全体を扱えます。

式を整理して `(range fun p => ↑p / ↑↑q).Countable` という形で考えてみましょう。
"

/-- 分母固定の集合は可算。 -/
Statement (q : TextII.PosNat) : (TextII.denominatorRow q).Countable := by
  Hint (strict := true) "分母固定の集合を写像の像に展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.denominatorRow`"
  unfold TextII.denominatorRow
  Hint (strict := true) "整数の可算性と像の定理を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.countableRange (fun p : ℤ => (p : ℚ) / ({q}.val : ℚ))`"
  exact TextII.countableRange (fun p : ℤ => (p : ℚ) / (q.val : ℚ))

NewDefinition TextII.denominatorRow
NewTheorem TextII.exercise19_8

Conclusion "
### 紙の証明
正の分母 q を固定し、整数 z を z/q に送る。この写像の像が指定された行に等しい。整数全体は可算であり、可算集合の像も可算なので、この行は可算である。
"
