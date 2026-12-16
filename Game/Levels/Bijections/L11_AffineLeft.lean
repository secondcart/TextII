import Game.Topics.Bijections

World "Bijections"
Level 11
Title "一次写像の逆：左から合成"

Introduction "
一次写像の逆の候補は y ↦ (y-1)/2 です。まず g ∘ f = id を確認します。
"

/-- 一次写像の逆：左から合成。 -/
Statement : TextII.affineInv ∘ TextII.affine = id := by
  Hint (strict := true) "写像の外延性により任意の入力 x での等号を示します。"
  Hint (hidden := true) (strict := true) "入力例　`funext x`"
  funext x
  Hint (strict := true) "affine の後に affineInv を作用させる式に展開します。"
  Hint (hidden := true) (strict := true) "入力例　`change (2 * {x} + 1 - 1) / 2 = {x}`"
  change (2 * x + 1 - 1) / 2 = x
  Hint (strict := true) "計算によって元の {x} に戻ることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

NewDefinition TextII.affineInv
NewTheorem TextII.affineBijective TextII.bijectiveIffUnique

Conclusion "
### 証明を振り返る
先に 2 倍して 1 を足し、その後 1 を引いて 2 で割ると入力が戻ります。定義域側での恒等写像を確かめたことになります。
"
