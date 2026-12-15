import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 26
Title "補充演習B：限定された集合形成から普遍集合を否定する"

Introduction "hSep は今回必要な限定されたRussellの条件を満たす対象の存在仮定です。任意の関係 E がこの条件を満たすとは主張していません。"

/-- 補充演習B：限定された集合形成から普遍集合を否定する。 -/
Statement {U : Type*} (E : U → U → Prop) (hSep : ∀ A : U, ∃ R : U, TextII.BoundedRussellSpec E A R) : ¬ ∃ V : U, ∀ x : U, E x V := by
  Hint "すべての対象を含む V が存在すると仮定します。"
  intro h
  Hint "普遍集合の候補 V とその性質を取り出します。"
  rcases h with ⟨V, hV⟩
  Hint "限定された集合形成の存在仮定を V に適用します。"
  rcases hSep V with ⟨R, hR⟩
  Hint "演習22.1(2)から R が V の元でないことが分かります。"
  have hn : ¬ E R V := TextII.boundedRussellNotMem E V R hR
  Hint "普遍集合の仮定からは R が V の元なので矛盾します。"
  exact hn (hV R)


Conclusion "限定された集合形成の存在を仮定すると、すべての対象を含む対象は存在しません。"
