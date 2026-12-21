import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 9
Title "対応する元を除く：左逆写像"

Introduction "
第8問の写像で残った入力 x を送り、その結果を逆写像で戻します。部分型の等号を `Subtype.ext` で値の等号に直すと、元の全単射のどの性質が使えますか。
"

/-- 対応する元を除く：左逆写像。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p).symm (TextII.removePair e p x) = x := by
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "元の全単射の左逆写像条件を利用します。"
  Hint (hidden := true) "入力例　`exact {e}.symm_apply_apply {x}.val`"
  exact e.symm_apply_apply x.val

Conclusion "
### 証明を振り返る
制限した写像を順方向、逆方向とたどると元の入力に戻ります。部分型の等号には値の一致だけで十分です。
"
