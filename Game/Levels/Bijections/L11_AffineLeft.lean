import Game.Topics.Bijections

World "Bijections"
Level 11
Title "一次写像の逆：左から合成"

Introduction "一次写像の逆の候補は y ↦ (y-1)/2 です。まず g ∘ f = id を確認します。"

/-- 一次写像の逆：左から合成。 -/
Statement : TextII.affineInv ∘ TextII.affine = id := by
  Hint "写像の外延性により任意の入力 x での等号を示します。"
  funext x
  Hint "affine の後に affineInv を作用させる式に展開します。"
  change (2 * x + 1 - 1) / 2 = x
  Hint "計算によって元の x に戻ることを示します。"
  ring

NewDefinition TextII.affineInv
NewTheorem TextII.affineBijective TextII.bijectiveIffUnique

Conclusion "左側の合成が恒等写像であることを確認できました。"
