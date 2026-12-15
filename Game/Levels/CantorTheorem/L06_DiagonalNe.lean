import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 6
Title "対角集合はどの像とも異なる"

Introduction "集合が異なることを示すには、一つの元の所属条件が異なるだけで十分です。ここでは入力 a 自身を使います。"

/-- 対角集合はどの像とも異なる。 -/
Statement {α : Type*} (f : α → Set α) (a : α) : TextII.cantorDiagonal f ≠ f a := by
  Hint "集合が等しいと仮定します。"
  intro h
  Hint "対角集合の所属条件を取り出します。"
  have hi : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := TextII.cantorMemDiagonal f a
  Hint "仮定 h を逆方向に使い、右側の f a を対角集合に置き換えます。"
  rw [← h] at hi
  Hint "所属命題が自身の否定と同値になることはありません。"
  exact TextII.cantorNotIffNot (a ∈ TextII.cantorDiagonal f) hi

NewTheorem TextII.cantorMemDiagonal TextII.cantorNotIffNot

Conclusion "対角集合はどの像とも異なるを確認しました。"
