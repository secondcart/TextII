import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 14
Title "共通部分の存在"

Introduction "
共通部分は A の中から B にも属する元を取り出した集合です。B は述語を指定するパラメータです。
"

/-- 共通部分の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ E x B := by
  Hint (strict := true) "{A} を出発点、{B} への所属を条件とする分出の仮定を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hSep} {A}`"
  exact hSep A

NewTheorem TextII.separationRussell

Conclusion "
### 紙の証明
A を分出の出発点とし、B に属するという条件で元を選ぶ。こうして得た C に x が属することは、x が A にも B にも属することと同値である。これが求める共通部分の条件である。
"
