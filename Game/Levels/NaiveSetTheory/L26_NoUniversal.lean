import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 26
Title "補充演習B：限定された集合形成から普遍集合を否定する"

Introduction "hSep は今回必要な限定されたRussellの条件を満たす対象の存在仮定です。任意の関係 E がこの条件を満たすとは主張していません。"

/-- 補充演習B：限定された集合形成から普遍集合を否定する。 -/
Statement {U : Type*} (E : U → U → Prop) (hSep : ∀ A : U, ∃ R : U, TextII.BoundedRussellSpec E A R) : ¬ ∃ V : U, ∀ x : U, E x V := by
  Hint "すべての対象を含む V が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "普遍集合の候補 V とその性質を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨V, hV⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨V, hV⟩
  Hint "限定された集合形成の存在仮定を V に適用します。"
  Hint (hidden := true) "入力例：`rcases hSep V with ⟨R, hR⟩`。変数名は画面に合わせてください。"
  rcases hSep V with ⟨R, hR⟩
  Hint (strict := true) "演習22.1(2)から R が V の元でないことが分かります。"
  Hint (hidden := true) "入力例：`have hn : ¬ E R V := TextII.boundedRussellNotMem E V R hR`。変数名は画面に合わせてください。"
  have hn : ¬ E R V := TextII.boundedRussellNotMem E V R hR
  Hint "普遍集合の仮定からは R が V の元なので矛盾します。"
  Hint (hidden := true) "入力例：`exact hn (hV R)`。変数名は画面に合わせてください。"
  exact hn (hV R)


Conclusion "限定された集合形成の存在を仮定すると、すべての対象を含む対象は存在しません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 すべての対象を含む V が存在すると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 普遍集合の候補 V とその性質を取り出します。 Lean：`rcases h with ⟨V, hV⟩`\n3. 仮定を分解し、必要な証人や条件を取り出す。 限定された集合形成の存在仮定を V に適用します。 Lean：`rcases hSep V with ⟨R, hR⟩`\n4. 後で利用する中間結果を証明する。 演習22.1(2)から R が V の元でないことが分かります。 Lean：`have hn : ¬ E R V := TextII.boundedRussellNotMem E V R hR`\n5. 得られた証明を現在の結論に適用する。 普遍集合の仮定からは R が V の元なので矛盾します。 Lean：`exact hn (hV R)`"
