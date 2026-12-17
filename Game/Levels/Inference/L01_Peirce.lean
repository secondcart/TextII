import Game.Topics.Inference
open scoped Classical

World "Inference"
Level 1
Title "排中律で示すパースの法則"

Introduction "
命題変数にどのような真理値を割り当てても真になる論理式を**恒真式**といいます。今回は、含意が三つ重なったパースの法則 `((P → Q) → P) → P` を扱います。

一番外側の含意に注目しましょう。仮定 `(P → Q) → P` は「`P → Q` を示せば `P` が得られる」と読めます。では、`P` が成り立たない場合、`P → Q` はどうなるでしょうか。第2回第6問の排中律と、第3回第1問の「偽の仮定を持つ含意」を思い出してください。

この問題では `open scoped Classical` をあらかじめ指定しているので、そのまま `by_cases` を使えます。
"

/-- 排中律で示すパースの法則。 -/
Statement (P Q : Prop) : ((P → Q) → P) → P := by
  Hint "一番外側の矢印の左側 `(P → Q) → P` を、一つの仮定として受け取ります。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "結論の `P` が成り立つ場合と、成り立たない場合に分けましょう。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hp : {P}`"
  by_cases hp : P
  Hint "最初の場合は、場合分けで得た `{hp}` がすでに `P` の証明です。"
  Hint (hidden := true) "入力例　`exact {hp}`"
  exact hp
  Hint "今度の `{hp}` は `¬ P` の証明です。`{h}` を使って、`P` を示すためのゴールを `P → Q` に変えましょう。"
  Hint (hidden := true) "入力例　`apply {h}`"
  apply h
  Hint "`P → Q` を示すため、この含意の前提 `P` を仮定します。どの仮定と矛盾するでしょうか。"
  Hint (hidden := true) "入力例　`intro hpos`"
  intro hpos
  Hint "`P` と `¬ P` がそろいました。矛盾から `Q` を導くため、ゴールを `False` に変えます。"
  Hint (hidden := true) "入力例　`exfalso`"
  exfalso
  Hint "`{hp}` は `P → False` と読めます。これに `P` の証明 `{hpos}` を渡しましょう。"
  Hint (hidden := true) "入力例　`exact {hp} {hpos}`"
  exact hp hpos

NewTactic «classical»

Conclusion "
### 紙の証明
`(P → Q) → P` を仮定し、排中律で場合を分けます。`P` が成り立つ場合は、それが結論です。

`¬ P` が成り立つ場合は、まず `P → Q` を示します。一時的に `P` を仮定すると `¬ P` と矛盾するので、`Q` が従います。これで `P → Q` が示せたので、最初の仮定から `P` が得られます。

`intro hpos` で仮定した `P` は、`P → Q` を証明する間だけ使いました。最後に結論の `P` を与えるのは、`apply h` で使った最初の仮定です。
"
