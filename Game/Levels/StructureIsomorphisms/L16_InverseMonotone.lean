import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 16
Title "全順序からの順序を保つ全単射の逆も順序を保つ"

Introduction "全順序からの順序を保つ全単射の逆も順序を保つ。定義と既習の定理を一つずつ使いましょう。"

/-- 全順序からの順序を保つ全単射の逆も順序を保つ。 -/
Statement {α β : Type*} [LinearOrder α] [PartialOrder β] (e : α ≃ β) (hm : Monotone e) : Monotone e.symm := by
  Hint "終域の二元の大小関係を仮定します。"
  Hint (hidden := true) "入力例：`intro u v huv`。変数名は画面に合わせてください。"
  intro u v huv
  Hint "順序の反映を使います。"
  Hint (hidden := true) "入力例：`apply TextII.reflectsOrder e e.injective hm`。変数名は画面に合わせてください。"
  apply TextII.reflectsOrder e e.injective hm
  Hint "逆写像との合成を二箇所で書き換えます。"
  Hint (hidden := true) "入力例：`rw [e.apply_symm_apply u, e.apply_symm_apply v]`。変数名は画面に合わせてください。"
  rw [e.apply_symm_apply u, e.apply_symm_apply v]
  Hint "残った不等式は仮定です。"
  Hint (hidden := true) "入力例：`exact huv`。変数名は画面に合わせてください。"
  exact huv

NewTheorem TextII.reflectsOrder

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 終域の二元の大小関係を仮定します。 Lean：`intro u v huv`\n2. 結論を導く定理の前提を新たな目標とする。 順序の反映を使います。 Lean：`apply TextII.reflectsOrder e e.injective hm`\n3. 等式または同値を用いて書き換える。 逆写像との合成を二箇所で書き換えます。 Lean：`rw [e.apply_symm_apply u, e.apply_symm_apply v]`\n4. 得られた証明を現在の結論に適用する。 残った不等式は仮定です。 Lean：`exact huv`"
