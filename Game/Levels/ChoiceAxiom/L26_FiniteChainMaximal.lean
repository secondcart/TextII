import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 26
Title "有限非空の鎖は極大元を持つ"

Introduction "ここでは鎖という仮定はまだ必要ありません。有限半順序集合の非空部分集合の極大元の存在定理を利用します。"

/-- 有限非空の鎖は極大元を持つ。 -/
Statement (C : Set (Set (Fin 3))) (hne : C.Nonempty) : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ C) M := by
  Hint (strict := true) "有限型 Fin 3 の部分集合全体も有限なので、その部分集合 C も有限です。"
  Hint (hidden := true) "入力例：`have hfin : C.Finite := Set.toFinite C`。変数名は画面に合わせてください。"
  have hfin : C.Finite := Set.toFinite C
  Hint "有限非空集合には極大元が存在します。"
  Hint (hidden := true) "入力例：`exact Set.Finite.exists_maximal hfin hne`。変数名は画面に合わせてください。"
  exact Set.Finite.exists_maximal hfin hne

NewTheorem TextII.chainMaximalUpper Set.Finite.exists_maximal

Conclusion "有限非空の鎖は極大元を持つを証明できました。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 有限型 Fin 3 の部分集合全体も有限なので、その部分集合 C も有限です。 Lean：`have hfin : C.Finite := Set.toFinite C`\n2. 得られた証明を現在の結論に適用する。 有限非空集合には極大元が存在します。 Lean：`exact Set.Finite.exists_maximal hfin hne`"
