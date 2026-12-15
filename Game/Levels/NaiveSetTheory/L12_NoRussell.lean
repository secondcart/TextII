import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 12
Title "Russellの条件を満たす対象は存在しない"

Introduction "Russellの条件を満たす対象は存在しない。仮定と目標の意味を一つずつ確かめましょう。"

/-- Russellの条件を満たす対象は存在しない。 -/
Statement {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, TextII.RussellSpec E R := by
  Hint "条件を満たす対象が存在すると仮定します。"
  intro h
  Hint "証人 R とその満たす条件を取り出します。"
  rcases h with ⟨R, hR⟩
  Hint "前問の矛盾を適用します。"
  exact TextII.russellContradiction E R hR

NewTheorem TextII.russellContradiction

Conclusion "Russellの条件を満たす対象は存在しないを証明できました。"
