import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 7
Title "有限型：濃度と要素数の一致"

Introduction "前回の要素数の一意性と今回の濃度の一致を結び付けます。"

/-- 有限型：濃度と要素数の一致。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] : TextII.SameSize α β ↔ Fintype.card α = Fintype.card β := by
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "同じ濃度であると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "全単射 e を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e⟩
  Hint "全単射による要素数の一致を適用します。"
  Hint (hidden := true) "入力例：`exact Fintype.card_congr e`。変数名は画面に合わせてください。"
  exact Fintype.card_congr e
  Hint "要素数の等号を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "前問で証明した定理を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.cardEqToSize h`。変数名は画面に合わせてください。"
  exact TextII.cardEqToSize h

NewTheorem TextII.cardEqToSize

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値を二方向に分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 同じ濃度であると仮定します。 Lean：`intro h`\n3. 仮定を分解し、必要な証人や条件を取り出す。 全単射 e を取り出します。 Lean：`rcases h with ⟨e⟩`\n4. 得られた証明を現在の結論に適用する。 全単射による要素数の一致を適用します。 Lean：`exact Fintype.card_congr e`\n5. 仮定を置くか、任意の対象を固定する。 要素数の等号を仮定します。 Lean：`intro h`\n6. 得られた証明を現在の結論に適用する。 前問で証明した定理を適用します。 Lean：`exact TextII.cardEqToSize h`"
