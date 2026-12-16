import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 7
Title "対応する元を除く：逆方向の値"

Introduction "
逆写像 e.symm も、除いた元に到達しないことを示します。e.apply_symm_apply y は e (e.symm y) = y です。
"

/-- 対応する元を除く：逆方向の値。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : e.symm y.val ≠ p := by
  Hint (strict := true) "逆写像の値が {p} だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "等号に {e} を作用させます。途中で使う `{e} ({e}.symm ↑{y}) = {e} {p}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {e} ({e}.symm {y}.val) = {e} {p} := congrArg (fun x : {α} => {e} x) {h}`"
  have heq : e (e.symm y.val) = e p := congrArg (fun x : α => e x) h
  Hint (strict := true) "逆写像の条件により左辺を {y}.val に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{e}.apply_symm_apply] at {heq}`"
  rw [e.apply_symm_apply] at heq
  Hint (strict := true) "{y}.property と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {y}.property {heq}`"
  exact y.property heq

NewTheorem TextII.removeForward

Conclusion "
### 証明を振り返る
除いた値とは異なる出力を逆にたどると、除いた入力には戻りません。したがって逆写像も残った集合に制限できます。
"
