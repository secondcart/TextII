import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 24
Title "単射なら共通部分の像で等号"

Introduction "逆向きの包含では別々の入力が現れます。単射性により同じ入力だと示せます。"

/-- 単射なら共通部分の像で等号。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  Hint "双方向の包含を示します。"
  Hint (hidden := true) "入力例：`apply Set.Subset.antisymm`。変数名は画面に合わせてください。"
  apply Set.Subset.antisymm
  Hint "前問で証明済みの包含を使います。"
  Hint (hidden := true) "入力例：`exact TextII.imageInterSubset f S T`。変数名は画面に合わせてください。"
  exact TextII.imageInterSubset f S T
  Hint "逆方向：二つの像の共通部分に属する y を取ります。"
  Hint (hidden := true) "入力例：`intro y hy`。変数名は画面に合わせてください。"
  intro y hy
  Hint "二つの入力 s,t とそれぞれの所属・等号を取り出します。"
  Hint (hidden := true) "入力例：`rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩`。変数名は画面に合わせてください。"
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  Hint (strict := true) "二つの出力は同じ y に等しいので一致します。"
  Hint (hidden := true) "入力例：`have heq : f s = f t := hsy.trans hty.symm`。変数名は画面に合わせてください。"
  have heq : f s = f t := hsy.trans hty.symm
  Hint (strict := true) "単射性を使って入力の等号を得ます。"
  Hint (hidden := true) "入力例：`have hst : s = t := hf heq`。変数名は画面に合わせてください。"
  have hst : s = t := hf heq
  Hint "t を s に置き換えます。"
  Hint (hidden := true) "入力例：`subst t`。変数名は画面に合わせてください。"
  subst t
  Hint "同じ入力 s が両方の集合に属するので証人として使います。"
  Hint (hidden := true) "入力例：`exact ⟨s, ⟨hs, ht⟩, hsy⟩`。変数名は画面に合わせてください。"
  exact ⟨s, ⟨hs, ht⟩, hsy⟩

NewTheorem TextII.imageInterSubset

Conclusion "単射性が二つの証人を一つにまとめます。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 双方向の包含を示します。 Lean：`apply Set.Subset.antisymm`\n2. 得られた証明を現在の結論に適用する。 前問で証明済みの包含を使います。 Lean：`exact TextII.imageInterSubset f S T`\n3. 仮定を置くか、任意の対象を固定する。 逆方向：二つの像の共通部分に属する y を取ります。 Lean：`intro y hy`\n4. 仮定を分解し、必要な証人や条件を取り出す。 二つの入力 s,t とそれぞれの所属・等号を取り出します。 Lean：`rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩`\n5. 後で利用する中間結果を証明する。 二つの出力は同じ y に等しいので一致します。 Lean：`have heq : f s = f t := hsy.trans hty.symm`\n6. 後で利用する中間結果を証明する。 単射性を使って入力の等号を得ます。 Lean：`have hst : s = t := hf heq`\n7. 等しい対象を置き換える。 t を s に置き換えます。 Lean：`subst t`\n8. 得られた証明を現在の結論に適用する。 同じ入力 s が両方の集合に属するので証人として使います。 Lean：`exact ⟨s, ⟨hs, ht⟩, hsy⟩`"
