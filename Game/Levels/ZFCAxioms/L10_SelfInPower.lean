import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 10
Title "冪集合公理：集合自身は冪集合の元"

Introduction "冪集合公理：集合自身は冪集合の元。どの仮定が必要かを確認しながら証明しましょう。"

/-- 冪集合公理：集合自身は冪集合の元。 -/
Statement {U : Type*} (E : U → U → Prop) (hPower : TextII.PowerAxiom E) (A : U) : ∃ P : U, (∀ B : U, E B P ↔ TextII.ObjectSubset E B A) ∧ E A P := by
  Hint "冪集合公理から P と所属条件を得ます。"
  Hint (hidden := true) "入力例：`rcases hPower A with ⟨P, hP⟩`。変数名は画面に合わせてください。"
  rcases hPower A with ⟨P, hP⟩
  Hint "P とその所属条件を保持し、残る所属を証明します。"
  Hint (hidden := true) "入力例：`refine ⟨P, hP, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨P, hP, ?_⟩
  Hint "A への冪集合の所属を部分集合の条件に帰着します。"
  Hint (hidden := true) "入力例：`apply (hP A).mpr`。変数名は画面に合わせてください。"
  apply (hP A).mpr
  Hint "集合自身は自身の部分集合です。"
  Hint (hidden := true) "入力例：`exact TextII.objectSubsetRefl E A`。変数名は画面に合わせてください。"
  exact TextII.objectSubsetRefl E A

NewDefinition TextII.PowerAxiom
NewTheorem TextII.objectSubsetRefl

Conclusion "冪集合公理：集合自身は冪集合の元を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 冪集合公理から P と所属条件を得ます。 Lean：`rcases hPower A with ⟨P, hP⟩`\n2. 現在のゴールに対応する証明操作を行う。 P とその所属条件を保持し、残る所属を証明します。 Lean：`refine ⟨P, hP, ?_⟩`\n3. 結論を導く定理の前提を新たな目標とする。 A への冪集合の所属を部分集合の条件に帰着します。 Lean：`apply (hP A).mpr`\n4. 得られた証明を現在の結論に適用する。 集合自身は自身の部分集合です。 Lean：`exact TextII.objectSubsetRefl E A`"
