import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 7
Title "対応する元を除く：逆方向の値"

Introduction "逆写像 e.symm も、除いた元に到達しないことを示します。e.apply_symm_apply y は e (e.symm y) = y です。"

/-- 対応する元を除く：逆方向の値。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : e.symm y.val ≠ p := by
  Hint "逆写像の値が p だと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "等号に e を作用させます。"
  Hint (hidden := true) "入力例：`have heq : e (e.symm y.val) = e p := congrArg (fun x : α => e x) h`。変数名は画面に合わせてください。"
  have heq : e (e.symm y.val) = e p := congrArg (fun x : α => e x) h
  Hint "逆写像の条件により左辺を y.val に直します。"
  Hint (hidden := true) "入力例：`rw [e.apply_symm_apply] at heq`。変数名は画面に合わせてください。"
  rw [e.apply_symm_apply] at heq
  Hint "y.property と矛盾します。"
  Hint (hidden := true) "入力例：`exact y.property heq`。変数名は画面に合わせてください。"
  exact y.property heq

NewTheorem TextII.removeForward

Conclusion "逆方向も指定された部分型に値を取ります。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 逆写像の値が p だと仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 等号に e を作用させます。 Lean：`have heq : e (e.symm y.val) = e p := congrArg (fun x : α => e x) h`\n3. 等式または同値を用いて書き換える。 逆写像の条件により左辺を y.val に直します。 Lean：`rw [e.apply_symm_apply] at heq`\n4. 得られた証明を現在の結論に適用する。 y.property と矛盾します。 Lean：`exact y.property heq`"
