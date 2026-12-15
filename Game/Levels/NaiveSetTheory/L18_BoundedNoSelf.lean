import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 18
Title "限定されたRussellの対象も自己所属しない"

Introduction "限定されたRussellの対象も自己所属しない。仮定と目標の意味を一つずつ確かめましょう。"

/-- 限定されたRussellの対象も自己所属しない。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R R := by
  Hint "R が自分自身に属すると仮定します。"
  intro hRR
  Hint "R 自身への所属条件を順方向に適用します。"
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  Hint "連言の第二成分が仮定と矛盾します。"
  exact h.2 hRR


Conclusion "この自己所属の否定は限定されたRussellの条件から導いたもので、一般の対象について正則性を仮定したものではありません。"
