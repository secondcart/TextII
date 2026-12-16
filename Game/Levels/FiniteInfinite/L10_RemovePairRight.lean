import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 10
Title "対応する元を除く：右逆写像"

Introduction "逆方向についても同じ考え方を確認します。"

/-- 対応する元を除く：右逆写像。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : TextII.removePair e p ((TextII.removePair e p).symm y) = y := by
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "元の全単射の右逆写像条件を利用します。"
  Hint (hidden := true) "入力例：`exact e.apply_symm_apply y.val`。変数名は画面に合わせてください。"
  exact e.apply_symm_apply y.val


Conclusion "両側の逆写像条件を確認しました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 部分型の等号を値の等号に帰着します。 Lean：`apply Subtype.ext`\n2. 得られた証明を現在の結論に適用する。 元の全単射の右逆写像条件を利用します。 Lean：`exact e.apply_symm_apply y.val`"
