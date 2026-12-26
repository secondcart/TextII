import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 8
Title "写像のグラフに入る組"

Introduction "
第13回の写像のグラフを、型で範囲を決める例として読み直します。`f : α → β` に対して、直積型 `α × β` のどんな組を残しましたか。
"

/-- 写像のグラフに入る組。 -/
Statement {α β : Type*} (f : α → β) (x : α) : (x, f x) ∈ TextII.graphOf f := by
  Hint "`TextII.graphOf` の条件は第二成分が第一成分の行き先に等しいことです。組 `({x}, {f} {x})` で両辺を比べましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
組 `(x, y)` がグラフに入る条件は `f x = y` です。`y` として `f x` を入れると同じ値どうしの等式になります。
"
