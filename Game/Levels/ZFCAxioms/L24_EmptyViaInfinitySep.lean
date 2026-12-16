import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 24
Title "無限と分出から空集合を得る"

Introduction "
この無限公理の表現では分出を使わなくても空集合の存在が得られます。ここでは別の構成経路を確認します。
"

/-- 無限と分出から空集合を得る。 -/
Statement {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  Hint (strict := true) "出発点となる対象 I を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hInf} with ⟨I, e, he, heI, hStep⟩`"
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  Hint (strict := true) "{I} に分出を適用して空集合を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.emptyExistsFromSeparation {E} {I} {hSep}`"
  exact TextII.emptyExistsFromSeparation E I hSep

NewTheorem TextII.emptyExistsFromSeparation TextII.infinityFirstSuccessor

Conclusion "
### 証明を振り返る
無限公理から分出の出発点になる集合を得ます。そこで決して真にならない条件を使えば、分出を通じても空集合を作れます。
"
