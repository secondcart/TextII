import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 9
Title "対応する元を除く：左逆写像"

Introduction "
全単射で対応する一組を両側から取り除きます。残った部分への写像とその逆写像を作れば、ひと回り小さな全単射が得られます。

部分型の等号は元の値の等号に帰着できます。
"

/-- 対応する元を除く：左逆写像。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p).symm (TextII.removePair e p x) = x := by
  Hint (strict := true) "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "元の全単射の左逆写像条件を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {e}.symm_apply_apply {x}.val`"
  exact e.symm_apply_apply x.val

Conclusion "
### 証明を振り返る
制限した写像を順方向、逆方向とたどると元の入力に戻ります。部分型の等号には値の一致だけで十分です。
"
