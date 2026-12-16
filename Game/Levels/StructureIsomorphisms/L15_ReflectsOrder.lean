import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 15
Title "全順序を定義域とする単射は順序を反映する"

Introduction "全射性はまだ不要です。定義域の全順序性・終域の反対称性・単射性・順序保存が重要です。"

/-- 全順序を定義域とする単射は順序を反映する。 -/
Statement {α β : Type*} [LinearOrder α] [PartialOrder β] (f : α → β) (hf : Function.Injective f) (hm : Monotone f) (x y : α) (hxy : f x ≤ f y) : x ≤ y := by
  Hint "反対の大小関係を仮定します。"
  Hint (hidden := true) "入力例：`by_contra hn`。変数名は画面に合わせてください。"
  by_contra hn
  Hint (strict := true) "定義域の全順序性から逆向きの狭義不等式が従います。"
  Hint (hidden := true) "入力例：`have hyx : y < x := lt_of_not_ge hn`。変数名は画面に合わせてください。"
  have hyx : y < x := lt_of_not_ge hn
  Hint (strict := true) "順序保存を使って終域で逆向きの不等式を得ます。"
  Hint (hidden := true) "入力例：`have hfyx : f y ≤ f x := hm (le_of_lt hyx)`。変数名は画面に合わせてください。"
  have hfyx : f y ≤ f x := hm (le_of_lt hyx)
  Hint (strict := true) "終域の反対称性を使います。"
  Hint (hidden := true) "入力例：`have he : f x = f y := le_antisymm hxy hfyx`。変数名は画面に合わせてください。"
  have he : f x = f y := le_antisymm hxy hfyx
  Hint (strict := true) "単射性で元の等号に戻ります。"
  Hint (hidden := true) "入力例：`have heq : x = y := hf he`。変数名は画面に合わせてください。"
  have heq : x = y := hf he
  Hint "元の等号から広義不等式を得て矛盾します。"
  Hint (hidden := true) "入力例：`exact hn (le_of_eq heq)`。変数名は画面に合わせてください。"
  exact hn (le_of_eq heq)

NewTheorem TextII.idReverseNotPreserving

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 結論の否定を仮定して矛盾を導く。 反対の大小関係を仮定します。 Lean：`by_contra hn`\n2. 後で利用する中間結果を証明する。 定義域の全順序性から逆向きの狭義不等式が従います。 Lean：`have hyx : y < x := lt_of_not_ge hn`\n3. 後で利用する中間結果を証明する。 順序保存を使って終域で逆向きの不等式を得ます。 Lean：`have hfyx : f y ≤ f x := hm (le_of_lt hyx)`\n4. 後で利用する中間結果を証明する。 終域の反対称性を使います。 Lean：`have he : f x = f y := le_antisymm hxy hfyx`\n5. 後で利用する中間結果を証明する。 単射性で元の等号に戻ります。 Lean：`have heq : x = y := hf he`\n6. 得られた証明を現在の結論に適用する。 元の等号から広義不等式を得て矛盾します。 Lean：`exact hn (le_of_eq heq)`"
