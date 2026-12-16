import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 1
Title "集合自身は後者に属する"

Introduction "前のワールドの SuccessorSpec は一つの後者の条件です。SuccMapSpec はそれを全入力に要求します。E は抽象的な所属関係です。"

/-- 集合自身は後者に属する。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (x : U) : E x (s x) := by
  Hint "後者の所属条件の逆方向を使います。"
  Hint (hidden := true) "入力例：`apply (hs x x).mpr`。変数名は画面に合わせてください。"
  apply (hs x x).mpr
  Hint "元の集合自身に等しいことを示します。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint "x は x に等しいです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.SuccMapSpec

Conclusion "集合自身は後者に属するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 後者の所属条件の逆方向を使います。 Lean：`apply (hs x x).mpr`\n2. 選言の右側を示す。 元の集合自身に等しいことを示します。 Lean：`right`\n3. 両辺が定義上等しいことを確認する。 x は x に等しいです。 Lean：`rfl`"
