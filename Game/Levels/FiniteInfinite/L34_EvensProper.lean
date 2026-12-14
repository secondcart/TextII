import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 34
Title "正の偶数全体は真部分集合"

Introduction "1が正の自然数でありながら正の偶数でないことを使います。"

/-- 正の偶数全体は真部分集合。 -/
Statement : TextII.positiveEvens ≠ Set.univ := by
  Hint "等しいと仮定します。"
  intro h
  Hint "1が正の偶数でないという定理を使います。"
  apply TextII.oneNotPositiveEven
  Hint "等号の仮定で全体集合に書き換えます。"
  rw [h]
  Hint "全体集合への所属は真です。"
  exact Set.mem_univ TextII.posOne

NewTheorem TextII.oneNotPositiveEven

Conclusion "正の偶数は正の自然数全体の真部分集合です。"
