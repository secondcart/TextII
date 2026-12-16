import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 8
Title "OrderIsoは順序の同値を持つ"

Introduction "Equiv は全単射のみ、OrderIso は順序の保存と反映まで含むデータです。"

/-- OrderIsoは順序の同値を持つ。 -/
Statement (x y : ℤ) : TextII.shiftOrderIso x ≤ TextII.shiftOrderIso y ↔ x ≤ y := by
  Hint "順序同型の元の写像を明示します。"
  Hint (hidden := true) "入力例：`change TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y`。変数名は画面に合わせてください。"
  change TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y
  Hint "証明済みの順序の同値を使います。"
  Hint (hidden := true) "入力例：`exact TextII.shiftOrderIff x y`。変数名は画面に合わせてください。"
  exact TextII.shiftOrderIff x y

NewDefinition TextII.shiftOrderIso OrderIso
NewTheorem TextII.shiftOrderIff

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 順序同型の元の写像を明示します。 Lean：`change TextII.shiftEquiv x ≤ TextII.shiftEquiv y ↔ x ≤ y`\n2. 得られた証明を現在の結論に適用する。 証明済みの順序の同値を使います。 Lean：`exact TextII.shiftOrderIff x y`"
