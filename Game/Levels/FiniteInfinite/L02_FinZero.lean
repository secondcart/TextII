import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 2
Title "Fin 0 に元は存在しない"

Introduction "Nonempty は対象が少なくとも一つ存在するという命題です。Fin 0 の元が存在すると矛盾します。"

/-- Fin 0 に元は存在しない。 -/
Statement : ¬ Nonempty (Fin 0) := by
  Hint "元が存在すると仮定します。"
  intro h
  Hint "存在する元 i を取り出します。"
  rcases h with ⟨i⟩
  Hint "i の範囲条件を取り出します。"
  have hi : i.val < 0 := i.isLt
  Hint "自然数が0未満になることはありません。"
  omega


Conclusion "Fin.elim0 i でも空型から任意の結論を得られます。"
