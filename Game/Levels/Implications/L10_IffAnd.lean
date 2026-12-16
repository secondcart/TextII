import Game.Topics.Implications

World "Implications"
Level 10
Title "同値と双方向の含意"

Introduction "
同値 P ↔ Q は、P → Q と Q → P の両方が成り立つことです。両方偽でも同値は真になります。ここでは結合記号と論理式全体の同値性を区別しますが、Leanでは任意の P,Q について ↔ を証明します。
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
P と Q が同値なら、一方をもう一方に移す二つの含意が得られます。逆にこの二つがそろえば、同値の定義をちょうど満たします。どちらが真であるかを決める必要はありません。
"
