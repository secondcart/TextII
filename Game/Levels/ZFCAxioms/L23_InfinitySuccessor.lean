import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 23
Title "無限公理：後者について閉じていること"

Introduction "無限公理：後者について閉じていること。どの仮定が必要かを確認しながら証明しましょう。"

/-- 無限公理：後者について閉じていること。 -/
Statement {U : Type*} (E : U → U → Prop) (hInf : TextII.InfinityAxiom E) : ∃ I e s : U, TextII.EmptySpec E e ∧ E e I ∧ E s I ∧ TextII.SuccessorSpec E e s := by
  Hint "帰納的な対象とその条件を取り出します。"
  rcases hInf with ⟨I, e, he, heI, hStep⟩
  Hint "空集合 e に後者の存在条件を適用します。"
  rcases hStep e heI with ⟨s, hsI, hs⟩
  Hint "最初の二つの段階と所属条件をまとめます。"
  exact ⟨I, e, s, he, heI, hsI, hs⟩

NewTheorem TextII.infinityGivesEmpty

Conclusion "無限公理：後者について閉じていることを証明できました。"
