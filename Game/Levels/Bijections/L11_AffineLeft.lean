import Game.Topics.Bijections

World "Bijections"
Level 11
Title "一次写像の逆：左から合成"

Introduction "一次写像の逆の候補は y ↦ (y-1)/2 です。まず g ∘ f = id を確認します。"

/-- 一次写像の逆：左から合成。 -/
Statement : TextII.affineInv ∘ TextII.affine = id := by
  Hint "写像の外延性により任意の入力 x での等号を示します。"
  Hint (hidden := true) "入力例：`funext x`。変数名は画面に合わせてください。"
  funext x
  Hint "affine の後に affineInv を作用させる式に展開します。"
  Hint (hidden := true) "入力例：`change (2 * x + 1 - 1) / 2 = x`。変数名は画面に合わせてください。"
  change (2 * x + 1 - 1) / 2 = x
  Hint "計算によって元の x に戻ることを示します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring

NewDefinition TextII.affineInv
NewTheorem TextII.affineBijective TextII.bijectiveIffUnique

Conclusion "左側の合成が恒等写像であることを確認できました。\n\n### 証明の流れとLeanの対応\n1. 任意の入力での値の一致を示す。 写像の外延性により任意の入力 x での等号を示します。 Lean：`funext x`\n2. 定義上等しい具体的な式に読み替える。 affine の後に affineInv を作用させる式に展開します。 Lean：`change (2 * x + 1 - 1) / 2 = x`\n3. 環の演算規則で多項式の等式を確認する。 計算によって元の x に戻ることを示します。 Lean：`ring`"
