import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 7
Title "対応する元を除く：逆方向の値"

Introduction "逆写像 e.symm も、除いた元に到達しないことを示します。e.apply_symm_apply y は e (e.symm y) = y です。"

/-- 対応する元を除く：逆方向の値。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : e.symm y.val ≠ p := by
  Hint "逆写像の値が p だと仮定します。"
  intro h
  Hint "等号に e を作用させます。"
  have heq : e (e.symm y.val) = e p := congrArg (fun x : α => e x) h
  Hint "逆写像の条件により左辺を y.val に直します。"
  rw [e.apply_symm_apply] at heq
  Hint "y.property と矛盾します。"
  exact y.property heq

NewTheorem TextII.removeForward

Conclusion "逆方向も指定された部分型に値を取ります。"
