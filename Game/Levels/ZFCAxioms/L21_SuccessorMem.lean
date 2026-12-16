import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 21
Title "集合論的後者：元の集合自身が属する"

Introduction "集合論的後者：元の集合自身が属する。どの仮定が必要かを確認しながら証明しましょう。"

/-- 集合論的後者：元の集合自身が属する。 -/
Statement {U : Type*} (E : U → U → Prop) (x s : U) (hs : TextII.SuccessorSpec E x s) : E x s := by
  Hint "後者の所属条件の逆方向を使います。"
  Hint (hidden := true) "入力例：`apply (hs x).mpr`。変数名は画面に合わせてください。"
  apply (hs x).mpr
  Hint "右側の等号 x = x を示します。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint "反射律で証明できます。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.SuccessorSpec

Conclusion "集合論的後者：元の集合自身が属するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 後者の所属条件の逆方向を使います。 Lean：`apply (hs x).mpr`\n2. 選言の右側を示す。 右側の等号 x = x を示します。 Lean：`right`\n3. 両辺が定義上等しいことを確認する。 反射律で証明できます。 Lean：`rfl`"
