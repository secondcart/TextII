import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 9
Title "対応する元を除く：左逆写像"

Introduction "部分型の等号は元の値の等号に帰着できます。"

/-- 対応する元を除く：左逆写像。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p).symm (TextII.removePair e p x) = x := by
  Hint "部分型の等号を値の等号に帰着します。"
  apply Subtype.ext
  Hint "元の全単射の左逆写像条件を利用します。"
  exact e.symm_apply_apply x.val


Conclusion "除いた後も逆写像条件が成立します。"
