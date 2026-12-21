import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 6
Title "対応する元を除く：順方向の値"

Introduction "
全単射 e から、入力 p と出力 `e p` の組を取り除きます。残った入力が `e p` に写ってしまうことはありますか。`x.property` は x が残った側の元である証明です。
"

/-- 対応する元を除く：順方向の値。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : e x.val ≠ e p := by
  Hint "`{e} {x}.val = {e} {p}` と仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "{e} の単射性から `{x}.val = {p}` を導き、`{x}.property` に矛盾させます。"
  Hint (hidden := true) "入力例　`exact {x}.property ({e}.injective {h})`"
  exact x.property (e.injective h)

Conclusion "
### 証明を振り返る
元を一つ除いた後も、残った入力での値は元の全単射と同じです。単射性により、除いた元の行き先にほかの入力が写ることはありません。
"
