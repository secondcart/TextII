import Game.Topics.Bijections

World "Bijections"
Level 11
Title "一次写像の逆：左から合成"

Introduction "
第4問で出力から入力を求めた手順を写像 `TextII.affineInv` として使います。まず `TextII.affine` を作用させ、次にその操作を逆順に取り消すと、どの入力も元に戻るでしょうか。
"

/-- 一次写像の逆：左から合成。 -/
Statement : TextII.affineInv ∘ TextII.affine = id := by
  Hint "写像の外延性により任意の入力 x での等号を示します。"
  Hint (hidden := true) "入力例　`funext x`"
  funext x
  Hint "一次写像を先に、元に戻す操作を後に計算すると、どんな式になりますか。"
  Hint (hidden := true) "入力例　`change (2 * {x} + 1 - 1) / 2 = {x}`"
  change (2 * x + 1 - 1) / 2 = x
  Hint "計算によって元の {x} に戻ることを示します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewDefinition TextII.affineInv
NewTheorem TextII.affineBijective TextII.bijectiveIffUnique

Conclusion "
### 証明を振り返る
先に 2 倍して 1 を足し、その後 1 を引いて 2 で割ると入力が戻ります。定義域側での恒等写像を確かめたことになります。
"
