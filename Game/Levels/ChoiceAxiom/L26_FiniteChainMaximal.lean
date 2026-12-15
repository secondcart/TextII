import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 26
Title "有限非空の鎖は極大元を持つ"

Introduction "ここでは鎖という仮定はまだ必要ありません。有限半順序集合の非空部分集合の極大元の存在定理を利用します。"

/-- 有限非空の鎖は極大元を持つ。 -/
Statement (C : Set (Set (Fin 3))) (hne : C.Nonempty) : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ C) M := by
  Hint "有限型 Fin 3 の部分集合全体も有限なので、その部分集合 C も有限です。"
  have hfin : C.Finite := Set.toFinite C
  Hint "有限非空集合には極大元が存在します。"
  exact Set.Finite.exists_maximal hfin hne

NewTheorem TextII.chainMaximalUpper Set.Finite.exists_maximal

Conclusion "有限非空の鎖は極大元を持つを証明できました。"
