import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 17
Title "補充演習A：R(A)はAの部分集合"

Introduction "補充演習A：R(A)はAの部分集合。仮定と目標の意味を一つずつ確かめましょう。"

/-- 補充演習A：R(A)はAの部分集合。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A := by
  Hint "R に属する任意の対象 x を取ります。"
  intro x hx
  Hint "限定された所属条件の順方向を適用します。"
  have h : E x A ∧ ¬ E x x := (hR x).mp hx
  Hint "連言の第一成分が A への所属です。"
  exact h.1

NewDefinition TextII.ObjectSubset

Conclusion "補充演習A：R(A)はAの部分集合を証明できました。"
