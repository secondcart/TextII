import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 1
Title "Fin n の元に含まれる範囲の証明"

Introduction "教科書の番号は1から n、Leanの Fin n は0から n-1です。i.val は自然数、i.isLt は i.val < n の証明です。"

/-- Fin n の元に含まれる範囲の証明。 -/
Statement (n : ℕ) (i : Fin n) : i.val < n := by
  Hint "Fin の範囲の証明を取り出します。"
  exact i.isLt


Conclusion "型の中に範囲条件が含まれています。"
