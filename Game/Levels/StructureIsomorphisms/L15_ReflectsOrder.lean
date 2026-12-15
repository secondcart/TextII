import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 15
Title "全順序を定義域とする単射は順序を反映する"

Introduction "全射性はまだ不要です。定義域の全順序性・終域の反対称性・単射性・順序保存が重要です。"

/-- 全順序を定義域とする単射は順序を反映する。 -/
Statement {α β : Type*} [LinearOrder α] [PartialOrder β] (f : α → β) (hf : Function.Injective f) (hm : Monotone f) (x y : α) (hxy : f x ≤ f y) : x ≤ y := by
  Hint "反対の大小関係を仮定します。"
  by_contra hn
  Hint "定義域の全順序性から逆向きの狭義不等式が従います。"
  have hyx : y < x := lt_of_not_ge hn
  Hint "順序保存を使って終域で逆向きの不等式を得ます。"
  have hfyx : f y ≤ f x := hm (le_of_lt hyx)
  Hint "終域の反対称性を使います。"
  have he : f x = f y := le_antisymm hxy hfyx
  Hint "単射性で元の等号に戻ります。"
  have heq : x = y := hf he
  Hint "元の等号から広義不等式を得て矛盾します。"
  exact hn (le_of_eq heq)

NewTheorem TextII.idReverseNotPreserving

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
