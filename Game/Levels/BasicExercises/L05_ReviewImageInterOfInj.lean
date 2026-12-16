import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 5
Title "演習28.3-A：単射なら像の共通部分の等式が成立"

Introduction "第15ワールドの要素追跡を復習します。一方向の包含は単射性なしで成立します。"

/-- 演習28.3-A：単射なら像の共通部分の等式が成立。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  Hint "相互包含を示します。"
  Hint (hidden := true) "入力例：`apply Set.Subset.antisymm`。変数名は画面に合わせてください。"
  apply Set.Subset.antisymm
  Hint "常に成立する包含を使います。"
  Hint (hidden := true) "入力例：`exact TextII.imageInterSubset f S T`。変数名は画面に合わせてください。"
  exact TextII.imageInterSubset f S T
  Hint "逆方向の元を取ります。"
  Hint (hidden := true) "入力例：`intro y hy`。変数名は画面に合わせてください。"
  intro y hy
  Hint "二つの像から原像を取り出します。"
  Hint (hidden := true) "入力例：`rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩`。変数名は画面に合わせてください。"
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  Hint (strict := true) "二つの原像が同じ値に写ることを示します。"
  Hint (hidden := true) "入力例：`have he : f s = f t := hsy.trans hty.symm`。変数名は画面に合わせてください。"
  have he : f s = f t := hsy.trans hty.symm
  Hint (strict := true) "単射性で元の等号に戻します。"
  Hint (hidden := true) "入力例：`have hst : s = t := hf he`。変数名は画面に合わせてください。"
  have hst : s = t := hf he
  Hint "二つの証人を一つにまとめます。"
  Hint (hidden := true) "入力例：`subst t`。変数名は画面に合わせてください。"
  subst t
  Hint "共通部分に属する原像を示します。"
  Hint (hidden := true) "入力例：`exact ⟨s, ⟨hs, ht⟩, hsy⟩`。変数名は画面に合わせてください。"
  exact ⟨s, ⟨hs, ht⟩, hsy⟩

NewTheorem TextII.reviewRationalSquareLogical

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 相互包含を示します。 Lean：`apply Set.Subset.antisymm`\n2. 得られた証明を現在の結論に適用する。 常に成立する包含を使います。 Lean：`exact TextII.imageInterSubset f S T`\n3. 仮定を置くか、任意の対象を固定する。 逆方向の元を取ります。 Lean：`intro y hy`\n4. 仮定を分解し、必要な証人や条件を取り出す。 二つの像から原像を取り出します。 Lean：`rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩`\n5. 後で利用する中間結果を証明する。 二つの原像が同じ値に写ることを示します。 Lean：`have he : f s = f t := hsy.trans hty.symm`\n6. 後で利用する中間結果を証明する。 単射性で元の等号に戻します。 Lean：`have hst : s = t := hf he`\n7. 等しい対象を置き換える。 二つの証人を一つにまとめます。 Lean：`subst t`\n8. 得られた証明を現在の結論に適用する。 共通部分に属する原像を示します。 Lean：`exact ⟨s, ⟨hs, ht⟩, hsy⟩`"
