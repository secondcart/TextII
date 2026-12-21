import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 7
Title "対応する元を除く：逆方向の値"

Introduction "
第6問の対応を逆にたどってみましょう。出力が `e p` と異なるのに、`e.symm` で p に戻ることはありますか。`e.apply_symm_apply y` は `e (e.symm y) = y` を表します。
"

/-- 対応する元を除く：逆方向の値。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : e.symm y.val ≠ p := by
  Hint "逆写像の値が {p} だと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "仮定の等式の両辺に {e} を作用させると、どの出力どうしを比べられますか。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {e} ({e}.symm {y}.val) = {e} {p} := congrArg {e} {h}`"
  have heq : e (e.symm y.val) = e p := congrArg e h
  Hint "逆写像の条件により左辺を `{y}.val` に直します。"
  Hint (hidden := true) "入力例　`rw [{e}.apply_symm_apply] at {heq}`"
  rw [e.apply_symm_apply] at heq
  Hint "`{y}.property` と矛盾します。"
  Hint (hidden := true) "入力例　`exact {y}.property {heq}`"
  exact y.property heq

NewTheorem TextII.removeForward

Conclusion "
### 証明を振り返る
除いた値とは異なる出力を逆にたどると、除いた入力には戻りません。したがって逆写像も残った集合に制限できます。
"
