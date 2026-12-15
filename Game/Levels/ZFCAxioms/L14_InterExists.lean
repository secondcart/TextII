import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 14
Title "演習23.1(2)-A：共通部分の存在"

Introduction "共通部分は A の中から B にも属する元を取り出した集合です。B は述語を指定するパラメータです。"

/-- 演習23.1(2)-A：共通部分の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ E x B := by
  Hint "A を出発点、B への所属を条件とする分出の仮定を適用します。"
  exact hSep A

NewTheorem TextII.separationRussell

Conclusion "演習23.1(2)-A：共通部分の存在を証明できました。"
