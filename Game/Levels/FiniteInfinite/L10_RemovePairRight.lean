import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 10
Title "対応する元を除く：右逆写像"

Introduction "
今度は残った出力 y から逆向きに出発します。第9問とは写像の順序が逆です。y に戻ることを保証するのはどちらの逆写像条件でしょうか。
"

/-- 対応する元を除く：右逆写像。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (y : {y : β // y ≠ e p}) : TextII.removePair e p ((TextII.removePair e p).symm y) = y := by
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "元の全単射の右逆写像条件を利用します。"
  Hint (hidden := true) "入力例　`exact {e}.apply_symm_apply {y}.val`"
  exact e.apply_symm_apply y.val

Conclusion "
### 証明を振り返る
出力の側から出発しても、逆写像の後に元の写像を使えば同じ出力に戻ります。除いた一組以外の対応に欠けはありません。
"
