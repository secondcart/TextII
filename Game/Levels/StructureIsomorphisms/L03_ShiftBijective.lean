import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 3
Title "全単射の情報を取り出す"

Introduction "Equiv は写像・逆写像・二つの逆写像の性質をまとめた型です。"

/-- 全単射の情報を取り出す。 -/
Statement : Function.Bijective TextII.shiftEquiv := by
  Hint "Equiv から単射性と全射性を得ます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "単射性です。"
  Hint (hidden := true) "入力例：`exact TextII.shiftEquiv.injective`。変数名は画面に合わせてください。"
  exact TextII.shiftEquiv.injective
  Hint "全射性です。"
  Hint (hidden := true) "入力例：`exact TextII.shiftEquiv.surjective`。変数名は画面に合わせてください。"
  exact TextII.shiftEquiv.surjective

NewDefinition TextII.shiftEquiv
NewTheorem TextII.shiftRightInv

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 Equiv から単射性と全射性を得ます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 単射性です。 Lean：`exact TextII.shiftEquiv.injective`\n3. 得られた証明を現在の結論に適用する。 全射性です。 Lean：`exact TextII.shiftEquiv.surjective`"
