import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 1
Title "外延性公理を適用する"

Introduction "
E は抽象的な所属関係です。Extensional E は外延性を表す命題で、定義しただけで成立するわけではありません。hExt を仮定として受け取ります。
"

/-- 外延性公理を適用する。 -/
Statement {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (A B : U) (h : ∀ x : U, E x A ↔ E x B) : A = B := by
  Hint (strict := true) "外延性の仮定に二つの対象と所属条件の同値を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hExt} {A} {B} {h}`"
  exact hExt A B h

NewDefinition TextII.Extensional

Conclusion "
### 証明を振り返る
外延性公理を仮定すると、任意の対象について二集合への所属が同値であれば二集合は等しくなります。集合の等しさを所属だけで判定できます。
"
