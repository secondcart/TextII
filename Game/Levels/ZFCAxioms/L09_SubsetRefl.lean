import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 9
Title "抽象的な部分集合の反射性"

Introduction "抽象的な部分集合の反射性。どの仮定が必要かを確認しながら証明しましょう。"

/-- 抽象的な部分集合の反射性。 -/
Statement {U : Type*} (E : U → U → Prop) (A : U) : TextII.ObjectSubset E A A := by
  Hint "A の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "同じ A への所属が結論です。"
  Hint (hidden := true) "入力例：`exact hx`。変数名は画面に合わせてください。"
  exact hx

NewTheorem TextII.binaryUnionExists

Conclusion "抽象的な部分集合の反射性を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 A の任意の元を取ります。 Lean：`intro x hx`\n2. 得られた証明を現在の結論に適用する。 同じ A への所属が結論です。 Lean：`exact hx`"
