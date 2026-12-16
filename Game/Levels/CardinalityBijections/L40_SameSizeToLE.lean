import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 40
Title "濃度の一致なら二方向の単射が存在する"

Introduction "全単射自身と逆写像はいずれも単射です。"

/-- 濃度の一致なら二方向の単射が存在する。 -/
Statement {α β : Type*} (h : TextII.SameSize α β) : TextII.SizeLE α β ∧ TextII.SizeLE β α := by
  Hint "全単射を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e⟩
  Hint "二方向の単射の存在を別々に示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "e の単射性を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.sizeLEOfInj e e.injective`。変数名は画面に合わせてください。"
  exact TextII.sizeLEOfInj e e.injective
  Hint "逆写像の単射性を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.sizeLEOfInj e.symm e.symm.injective`。変数名は画面に合わせてください。"
  exact TextII.sizeLEOfInj e.symm e.symm.injective

NewTheorem TextII.sizeLEAntisymm

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 全単射を取り出します。 Lean：`rcases h with ⟨e⟩`\n2. 結論を構成する条件を個別に示す。 二方向の単射の存在を別々に示します。 Lean：`constructor`\n3. 得られた証明を現在の結論に適用する。 e の単射性を利用します。 Lean：`exact TextII.sizeLEOfInj e e.injective`\n4. 得られた証明を現在の結論に適用する。 逆写像の単射性を利用します。 Lean：`exact TextII.sizeLEOfInj e.symm e.symm.injective`"
