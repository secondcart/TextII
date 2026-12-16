import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 8
Title "対応する元を除く：全単射の構成"

Introduction "
removePair は順方向と逆方向の写像を部分型に制限し、両側の逆写像条件を Subtype.ext と元の全単射から証明した構造です。定義は補助教材にも収録します。
"

/-- 対応する元を除く：全単射の構成。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p x).val = e x.val := by
  Hint (strict := true) "removePair の順方向の写像は元の {e} の制限です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.removePair
NewTheorem TextII.removeBackward

Conclusion "
### 証明を振り返る
対応する一組を取り除くと、残りの元について元の写像と逆写像が使えます。この二つを組み合わせれば残り同士の全単射になります。
"
