import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 12
Title "分出で作られた対象は出発点の部分集合"

Introduction "分出では出発点 A が不可欠です。SeparationFor は一つの述語に関する高階論理の教材用表現であり、一階の公理図式そのものではありません。"

/-- 分出で作られた対象は出発点の部分集合。 -/
Statement {U : Type*} (E : U → U → Prop) (P : U → Prop) (A : U) (hSep : TextII.SeparationFor E P) : ∃ B : U, TextII.ObjectSubset E B A ∧ (∀ x : U, E x B ↔ E x A ∧ P x) := by
  Hint "分出の仮定から B と所属条件を取り出します。"
  Hint (hidden := true) "入力例：`rcases hSep A with ⟨B, hB⟩`。変数名は画面に合わせてください。"
  rcases hSep A with ⟨B, hB⟩
  Hint "B の所属条件を保持し、部分集合であることを示します。"
  Hint (hidden := true) "入力例：`refine ⟨B, ?_, hB⟩`。変数名は画面に合わせてください。"
  refine ⟨B, ?_, hB⟩
  Hint "B の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "連言の第一成分が A への所属です。"
  Hint (hidden := true) "入力例：`exact ((hB x).mp hx).1`。変数名は画面に合わせてください。"
  exact ((hB x).mp hx).1

NewDefinition TextII.SeparationFor
NewTheorem TextII.typedSeparation

Conclusion "分出で作られた対象は出発点の部分集合を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 分出の仮定から B と所属条件を取り出します。 Lean：`rcases hSep A with ⟨B, hB⟩`\n2. 現在のゴールに対応する証明操作を行う。 B の所属条件を保持し、部分集合であることを示します。 Lean：`refine ⟨B, ?_, hB⟩`\n3. 仮定を置くか、任意の対象を固定する。 B の任意の元を取ります。 Lean：`intro x hx`\n4. 得られた証明を現在の結論に適用する。 連言の第一成分が A への所属です。 Lean：`exact ((hB x).mp hx).1`"
