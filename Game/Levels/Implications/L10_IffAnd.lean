import Game.Topics.Implications

World "Implications"
Level 10
Title "同値と双方向の含意"

Introduction "
`↔` は二つの命題を結んで、新しい命題を作る記号です。例えば `P ↔ Q` は、`P` と `Q` がともに真のときも、ともに偽のときも真です。一方だけが真なら偽です。

今回のゴールには `↔` が二つあります。内側の `P ↔ Q` と、二つの含意を並べた `(P → Q) ∧ (Q → P)` を、外側の `↔` で結んでいます。この二つの式がどんな `P`、`Q` でも同じ真理値を取ることを、互いに導き合う形で証明します。
"

/-- 同値と双方向の含意。 -/
Statement (P Q : Prop) : (P ↔ Q) ↔ ((P → Q) ∧ (Q → P)) := by
  Hint "外側の同値で、双方向の含意を取り出す操作と、組み立てる操作を分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず P と Q が同値だと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "二つの含意は「かつ」で結ばれています。一方向ずつ取り出します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "最初に必要なのは P を Q に送る順方向です。"
  Hint (hidden := true) "入力例　`exact {h}.mp`"
  exact h.mp
  Hint "残るのは Q を P に戻す逆方向です。"
  Hint (hidden := true) "入力例　`exact {h}.mpr`"
  exact h.mpr
  Hint "今度は出発点が二つの含意の連言です。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "左から P を Q に送る規則、右から Q を P に戻す規則を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hpq, hqp⟩`"
  rcases h with ⟨hpq, hqp⟩
  Hint "同値を作るため、順方向、逆方向の順にこの二つの規則を組にしましょう。"
  Hint (hidden := true) "入力例　`exact ⟨{hpq}, {hqp}⟩`"
  exact ⟨hpq, hqp⟩

Conclusion "
### 証明を振り返る
`h : P ↔ Q` があれば `h.mp` と `h.mpr` で二つの含意を取り出せます。逆に、`hpq : P → Q` と `hqp : Q → P` がそろえば、`⟨hpq, hqp⟩` で同値の証明を作れます。`P` や `Q` 自体の真偽を決める必要はありません。
"
