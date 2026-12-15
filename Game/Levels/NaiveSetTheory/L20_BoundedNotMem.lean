import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 20
Title "演習22.1(2)：R(A)はAの元ではない"

Introduction "演習22.1(2)：R(A)はAの元ではない。仮定と目標の意味を一つずつ確かめましょう。"

/-- 演習22.1(2)：R(A)はAの元ではない。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R A := by
  Hint "R が A の元だと仮定します。"
  intro hRA
  Hint "前問に追加仮定を渡して自己所属とその否定の同値を得ます。"
  have hi : E R R ↔ ¬ E R R := TextII.boundedRussellIff E A R hR hRA
  Hint "命題とその否定の同値は矛盾です。"
  exact TextII.cantorNotIffNot (E R R) hi

NewTheorem TextII.boundedRussellIff

Conclusion "否定されたのは R の存在ではなく R が A に属するという追加仮定です。"
