import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 6
Title "有限型：要素数の一致から濃度の一致"

Introduction "同じ個数の番号への全単射を使います。番号の個数を等号で書き換えてから、β への逆向きの全単射を作ります。"

/-- 有限型：要素数の一致から濃度の一致。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] (h : Fintype.card α = Fintype.card β) : TextII.SameSize α β := by
  Hint "α を番号に対応させ、番号から β への全単射を構成します。"
  Hint (hidden := true) "入力例：`refine ⟨(Fintype.equivFin α).trans ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨(Fintype.equivFin α).trans ?_⟩
  Hint "番号の個数を β の要素数に書き換えます。"
  Hint (hidden := true) "入力例：`rw [h]`。変数名は画面に合わせてください。"
  rw [h]
  Hint "β の番号付けの逆写像を選びます。"
  Hint (hidden := true) "入力例：`exact (Fintype.equivFin β).symm`。変数名は画面に合わせてください。"
  exact (Fintype.equivFin β).symm

NewTheorem TextII.sameSizeTrans

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 α を番号に対応させ、番号から β への全単射を構成します。 Lean：`refine ⟨(Fintype.equivFin α).trans ?_⟩`\n2. 等式または同値を用いて書き換える。 番号の個数を β の要素数に書き換えます。 Lean：`rw [h]`\n3. 得られた証明を現在の結論に適用する。 β の番号付けの逆写像を選びます。 Lean：`exact (Fintype.equivFin β).symm`"
