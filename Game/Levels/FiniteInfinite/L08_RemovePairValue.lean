import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 8
Title "一組を除いた全単射の値"

Introduction "
第6・7問で、除いた元にぶつからないことを両方向で確かめました。残りの元を対応させる `TextII.removePair e p` では、各入力に対する出力の値は変わるでしょうか。
"

/-- 一組を除いた全単射の値。 -/
Statement {α β : Type*} (e : α ≃ β) (p : α) (x : {x : α // x ≠ p}) : (TextII.removePair e p x).val = e x.val := by
  Hint "`removePair` の順方向の写像は元の {e} の制限です。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.removePair
NewTheorem TextII.removeBackward

Conclusion "
### 証明を振り返る
対応する一組を取り除くと、残りの元について元の写像と逆写像が使えます。この二つを組み合わせれば残り同士の全単射になります。
"
