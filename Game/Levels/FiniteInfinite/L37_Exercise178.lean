import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 37
Title "演習17.8-A：三元集合と二元集合"

Introduction "三つの相異なる元を Fin 3、二つを Fin 2 として表します。"

/-- 演習17.8-A：三元集合と二元集合。 -/
Statement : ¬ Nonempty (Fin 3 ≃ Fin 2) := by
  Hint "全単射が存在すると仮定します。"
  intro h
  Hint "その全単射を取り出します。"
  rcases h with ⟨e⟩
  Hint "命題17.2から番号の個数が等しいことを得ます。"
  have heq : (3 : ℕ) = 2 := TextII.finEquivSize 3 2 e
  Hint "矛盾する数値の等号を処理します。"
  norm_num at heq

NewTheorem TextII.posNatInfinite

Conclusion "有限集合は異なる個数の番号の集合と全単射になりません。"
