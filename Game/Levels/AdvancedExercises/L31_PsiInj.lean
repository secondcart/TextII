import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 31
Title "実数から無限0–1列への単射"

Introduction "全順序の三分律を利用して単射性を示します。"

/-- 実数から無限0–1列への単射。 -/
Statement : Function.Injective TextII.psi := by
  Hint "二つの列が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro x y h`。変数名は画面に合わせてください。"
  intro x y h
  Hint "実数の大小について三通りに分けます。"
  Hint (hidden := true) "入力例：`rcases lt_trichotomy x y with hlt | heq | hgt`。変数名は画面に合わせてください。"
  rcases lt_trichotomy x y with hlt | heq | hgt
  Hint "小さい場合は直前の定理に矛盾します。"
  Hint (hidden := true) "入力例：`exact False.elim (TextII.psiNeOfLt hlt h)`。変数名は画面に合わせてください。"
  exact False.elim (TextII.psiNeOfLt hlt h)
  Hint "等しい場合は結論そのものです。"
  Hint (hidden := true) "入力例：`exact heq`。変数名は画面に合わせてください。"
  exact heq
  Hint "逆の大小関係でも矛盾します。"
  Hint (hidden := true) "入力例：`exact False.elim (TextII.psiNeOfLt hgt h.symm)`。変数名は画面に合わせてください。"
  exact False.elim (TextII.psiNeOfLt hgt h.symm)

NewTheorem TextII.psiNeOfLt

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの列が等しいと仮定します。 Lean：`intro x y h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 実数の大小について三通りに分けます。 Lean：`rcases lt_trichotomy x y with hlt | heq | hgt`\n3. 得られた証明を現在の結論に適用する。 小さい場合は直前の定理に矛盾します。 Lean：`exact False.elim (TextII.psiNeOfLt hlt h)`\n4. 得られた証明を現在の結論に適用する。 等しい場合は結論そのものです。 Lean：`exact heq`\n5. 得られた証明を現在の結論に適用する。 逆の大小関係でも矛盾します。 Lean：`exact False.elim (TextII.psiNeOfLt hgt h.symm)`"
