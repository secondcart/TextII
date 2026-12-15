import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 16
Title "全順序からの順序を保つ全単射の逆も順序を保つ"

Introduction "全順序からの順序を保つ全単射の逆も順序を保つ。定義と既習の定理を一つずつ使いましょう。"

/-- 全順序からの順序を保つ全単射の逆も順序を保つ。 -/
Statement {α β : Type*} [LinearOrder α] [PartialOrder β] (e : α ≃ β) (hm : Monotone e) : Monotone e.symm := by
  Hint "終域の二元の大小関係を仮定します。"
  intro u v huv
  Hint "順序の反映を使います。"
  apply TextII.reflectsOrder e e.injective hm
  Hint "逆写像との合成を二箇所で書き換えます。"
  rw [e.apply_symm_apply u, e.apply_symm_apply v]
  Hint "残った不等式は仮定です。"
  exact huv

NewTheorem TextII.reflectsOrder

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
