import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 1
Title "Fin n の元に含まれる範囲の証明"

Introduction "教科書の番号は1から n、Leanの Fin n は0から n-1です。i.val は自然数、i.isLt は i.val < n の証明です。"

/-- Fin n の元に含まれる範囲の証明。 -/
Statement (n : ℕ) (i : Fin n) : i.val < n := by
  Hint "Fin の範囲の証明を取り出します。"
  Hint (hidden := true) "入力例：`exact i.isLt`。変数名は画面に合わせてください。"
  exact i.isLt


Conclusion "型の中に範囲条件が含まれています。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 Fin の範囲の証明を取り出します。 Lean：`exact i.isLt`"
