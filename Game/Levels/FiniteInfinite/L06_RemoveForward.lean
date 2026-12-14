import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 6
Title "対応する元を除く：順方向の値"

Introduction "全単射 e の定義域から p を除き、終域から e p を除きます。e.injective は単射性です。"

/-- 対応する元を除く：順方向の値。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : e x.val ≠ e p := by
  Hint "e x.val = e p と仮定します。"
  intro h
  Hint "e の単射性から x.val = p を導き、x.property に矛盾させます。"
  exact x.property (e.injective h)


Conclusion "除いた元に到達しないことを確認しました。"
