import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 22
Title "無限公理から空集合の存在"

Introduction "
この定式化の無限公理は空集合の存在を内部に含みます。I が自然数全体そのものだとは主張していません。
"

/-- 無限公理から空集合の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ e : U, TextII.EmptySpec E e := by
  Hint (strict := true) "帰納的な対象 I と空集合 e、三つの条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hInf} with ⟨I, e, he, heI, hStep⟩`"
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  Hint (strict := true) "{e} と元がないという条件を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{e}, {he}⟩`"
  exact ⟨e, he⟩

NewDefinition TextII.InfinityAxiom
NewTheorem TextII.successorSelfMem

Conclusion "
### 証明を振り返る
ここでの無限公理は、帰納的な集合とその中の空集合の存在を一緒に保証します。そのうち空集合に関する部分を使いました。
"
