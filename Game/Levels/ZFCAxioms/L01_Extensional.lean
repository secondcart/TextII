import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 1
Title "外延性公理を適用する"

Introduction "E は抽象的な所属関係です。Extensional E は外延性を表す命題で、定義しただけで成立するわけではありません。hExt を仮定として受け取ります。"

/-- 外延性公理を適用する。 -/
Statement {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (h : ∀ x : U, E x A ↔ E x B) : A = B := by
  Hint "外延性の仮定に二つの対象と所属条件の同値を渡します。"
  Hint (hidden := true) "入力例：`exact hExt A B h`。変数名は画面に合わせてください。"
  exact hExt A B h

NewDefinition TextII.Extensional

Conclusion "外延性公理を適用するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 外延性の仮定に二つの対象と所属条件の同値を渡します。 Lean：`exact hExt A B h`"
