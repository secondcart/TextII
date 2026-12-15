import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 15
Title "演習23.1(2)-B：差集合の存在"

Introduction "演習23.1(2)-B：差集合の存在。どの仮定が必要かを確認しながら証明しましょう。"

/-- 演習23.1(2)-B：差集合の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => ¬ E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ ¬ E x B := by
  Hint "A を出発点、B への非所属を条件とする分出の仮定を適用します。"
  exact hSep A

NewTheorem TextII.interExists

Conclusion "演習23.1(2)-B：差集合の存在を証明できました。"
