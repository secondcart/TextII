import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 25
Title "補充演習：空集合の一意存在"

Introduction "補充演習：空集合の一意存在。どの仮定が必要かを確認しながら証明しましょう。"

/-- 補充演習：空集合の一意存在。 -/
Statement {U : Type*} (E : U → U → Prop) (hExt : TextII.Extensional E) (hInf : TextII.InfinityAxiom E) (hSep : TextII.SeparationFor E (fun x => x ≠ x)) : ∃! e : U, TextII.EmptySpec E e := by
  Hint "無限と分出から存在する空集合を取り出します。"
  rcases TextII.emptyViaInfinitySeparation E hInf hSep with ⟨e, he⟩
  Hint "証人と条件を指定し、一意性を残します。"
  refine ⟨e, he, ?_⟩
  Hint "別の空集合 b を取ります。"
  intro b hb
  Hint "外延性から得た一意性を適用します。"
  exact TextII.emptyUnique E hExt b e hb he

NewTheorem TextII.emptyViaInfinitySeparation TextII.emptyUnique

Conclusion "補充演習：空集合の一意存在を証明できました。"
