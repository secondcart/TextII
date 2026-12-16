import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 15
Title "差集合の存在"

Introduction "
分出では、出発点 A の元のうち条件を満たすものだけを残せます。どの集合を出発点にし、残したい元をどう選ぶか考えましょう。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。
"

/-- 差集合の存在。 -/
Statement {U : Type*} (E : U → U → Prop) (A B : U) (hSep : TextII.SeparationFor E (fun x => ¬ E x B)) : ∃ C : U, ∀ x : U, E x C ↔ E x A ∧ ¬ E x B := by
  Hint (strict := true) "{A} を出発点、{B} への非所属を条件とする分出の仮定を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hSep} {A}`"
  exact hSep A

NewTheorem TextII.interExists

Conclusion "
### 紙の証明
A の中から B に属さない元を分出する。分出した集合に属するには、A の元であることと B の元でないことの両方が必要十分であり、これは差集合の所属条件に一致する。
"
