import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 10
Title "対応する元を除く：右逆写像"

Introduction "逆方向についても同じ考え方を確認します。"

/-- 対応する元を除く：右逆写像。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : TextII.removePair e p ((TextII.removePair e p).symm y) = y := by
  Hint "部分型の等号を値の等号に帰着します。"
  apply Subtype.ext
  Hint "元の全単射の右逆写像条件を利用します。"
  exact e.apply_symm_apply y.val


Conclusion "両側の逆写像条件を確認しました。"
