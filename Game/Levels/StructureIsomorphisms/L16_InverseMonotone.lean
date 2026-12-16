import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 16
Title "全順序からの順序を保つ全単射の逆も順序を保つ"

Introduction "
順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

式を整理して `u ≤ v` という形で考えてみましょう。
"

/-- 全順序からの順序を保つ全単射の逆も順序を保つ。 -/
Statement {α β : Type*} [LinearOrder α] [PartialOrder β] (e : α ≃ β) (hm : Monotone e) : Monotone e.symm := by
  Hint (strict := true) "終域の二元の大小関係を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro u v huv`"
  intro u v huv
  Hint (strict := true) "順序の反映を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.reflectsOrder {e} {e}.injective {hm}`"
  apply TextII.reflectsOrder e e.injective hm
  Hint (strict := true) "逆写像との合成を二箇所で書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{e}.apply_symm_apply {u}, {e}.apply_symm_apply {v}]`"
  rw [e.apply_symm_apply u, e.apply_symm_apply v]
  Hint (strict := true) "目標は `{u} ≤ {v}` です。残った不等式は仮定です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {huv}`"
  exact huv

NewTheorem TextII.reflectsOrder

Conclusion "
### 証明を振り返る
全単射の逆で得た二元を元の写像に通すと、比較したかった出力に戻ります。順序の反映を使って逆写像の単調性が従います。
"
