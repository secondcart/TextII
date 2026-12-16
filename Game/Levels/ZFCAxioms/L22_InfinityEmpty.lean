import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 22
Title "無限公理から空集合の存在"

Introduction "この定式化の無限公理は空集合の存在を内部に含みます。I が自然数全体そのものだとは主張していません。"

/-- 無限公理から空集合の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ e : U, TextII.EmptySpec E e := by
  Hint "帰納的な対象 I と空集合 e、三つの条件を取り出します。"
  Hint (hidden := true) "入力例：`rcases hInf with ⟨I, e, he, heI, hStep⟩`。変数名は画面に合わせてください。"
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  Hint "e と元がないという条件を使います。"
  Hint (hidden := true) "入力例：`exact ⟨e, he⟩`。変数名は画面に合わせてください。"
  exact ⟨e, he⟩

NewDefinition TextII.InfinityAxiom
NewTheorem TextII.successorSelfMem

Conclusion "無限公理から空集合の存在を証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 帰納的な対象 I と空集合 e、三つの条件を取り出します。 Lean：`rcases hInf with ⟨I, e, he, heI, hStep⟩`\n2. 得られた証明を現在の結論に適用する。 e と元がないという条件を使います。 Lean：`exact ⟨e, he⟩`"
