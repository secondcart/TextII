import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 10
Title "対応する元を除く：右逆写像"

Introduction "
全単射で対応する一組を両側から取り除きます。残った部分への写像とその逆写像を作れば、ひと回り小さな全単射が得られます。

逆方向についても同じ考え方を確認します。
"

/-- 対応する元を除く：右逆写像。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : TextII.removePair e p ((TextII.removePair e p).symm y) = y := by
  Hint (strict := true) "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "元の全単射の右逆写像条件を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {e}.apply_symm_apply {y}.val`"
  exact e.apply_symm_apply y.val

Conclusion "
### 証明を振り返る
出力の側から出発しても、逆写像の後に元の写像を使えば同じ出力に戻ります。除いた一組以外の対応に欠けはありません。
"
