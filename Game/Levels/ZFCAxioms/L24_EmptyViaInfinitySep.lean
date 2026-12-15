import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 24
Title "無限と分出から空集合を得る"

Introduction "この無限公理の表現では分出を使わなくても空集合の存在が得られます。ここでは教科書の別の構成経路を確認します。"

/-- 無限と分出から空集合を得る。 -/
Statement {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃ e : U, TextII.EmptySpec E e := by
  Hint "出発点となる対象 I を取り出します。"
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  Hint "I に分出を適用して空集合を得ます。"
  exact TextII.emptyExistsFromSeparation E I hSep

NewTheorem TextII.emptyExistsFromSeparation TextII.infinityFirstSuccessor

Conclusion "無限と分出から空集合を得るを証明できました。"
