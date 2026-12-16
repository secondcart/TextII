import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 7
Title "有限型：濃度と要素数の一致"

Introduction "
`SameSize α β` は二つの型に全単射が存在することです。全単射のデータと、それが存在するという命題を区別します。

前回の要素数の一意性と今回の濃度の一致を結び付けます。
"

/-- 有限型：濃度と要素数の一致。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] : TextII.SameSize α β ↔ Fintype.card α = Fintype.card β := by
  Hint (strict := true) "同値を二方向に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "同じ濃度であると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "全単射 e を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "全単射による要素数の一致を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Fintype.card_congr {e}`"
  exact Fintype.card_congr e
  Hint (strict := true) "要素数の等号を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "前問で証明した定理を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cardEqToSize {h}`"
  exact TextII.cardEqToSize h

NewTheorem TextII.cardEqToSize

Conclusion "
### 証明を振り返る
有限型の全単射は要素数を保ち、要素数が一致すれば番号を使って全単射が作れます。有限の場合の濃度は要素数で決まります。
"
