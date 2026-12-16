import Game.Doc.Support
import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 26
Title "有限非空の鎖は極大元を持つ"

Introduction "
ここでは鎖という仮定はまだ必要ありません。有限半順序集合の非空部分集合の極大元の存在定理を利用します。
"

/-- 有限非空の鎖は極大元を持つ。 -/
Statement (C : Set (Set (Fin 3))) (hne : C.Nonempty) : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ C) M := by
  Hint (strict := true) "有限型 Fin 3 の部分集合全体も有限なので、その部分集合 {C} も有限です。"
  Hint (hidden := true) (strict := true) "入力例　`have hfin : {C}.Finite := Set.toFinite {C}`"
  have hfin : C.Finite := Set.toFinite C
  Hint (strict := true) "有限非空集合には極大元が存在します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.Finite.exists_maximal {hfin} {hne}`"
  exact Set.Finite.exists_maximal hfin hne

NewTheorem TextII.chainMaximalUpper Set.Finite.exists_maximal Set.toFinite

Conclusion "
### 証明を振り返る
有限で空でない鎖では、より大きい元へ移る操作を際限なく続けることはできません。行き止まりの元が鎖の極大元です。
"
