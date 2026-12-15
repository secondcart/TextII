import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 11
Title "Russellの逆理：仮定から矛盾"

Introduction "Russellの逆理：仮定から矛盾。仮定と目標の意味を一つずつ確かめましょう。"

/-- Russellの逆理：仮定から矛盾。 -/
Statement {U : Type*} (E : U → U → Prop) (R : U) (hR : TextII.RussellSpec E R) : False := by
  Hint "前問で得た自己所属とその否定の同値を取り出します。"
  have h : E R R ↔ ¬ E R R := TextII.russellSelf E R hR
  Hint "第21ワールドの論理的補題を適用します。"
  exact TextII.cantorNotIffNot (E R R) h

NewTheorem TextII.russellSelf

Conclusion "矛盾は RussellSpec を満たす R を仮定したことから生じます。正則性公理は仮定していません。"
