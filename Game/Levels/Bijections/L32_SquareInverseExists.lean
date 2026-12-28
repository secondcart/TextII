import Game.Topics.Bijections

World "Bijections"
Level 32
Title "総仕上げ：平方写像の逆写像の存在"

Introduction "
第31問の全単射性から、二乗を両側から取り消す写像の存在が分かりますか。第20問の同値のどちらの向きを使うか考えてください。
"

/-- 総仕上げ：平方写像の逆写像の存在。 -/
Statement : ∃ g : TextII.NonnegReal → TextII.NonnegReal, g ∘ TextII.squareOnNonneg = id ∧ TextII.squareOnNonneg ∘ g = id := by
  Hint "全単射と逆写像の対応の順方向を使って、逆写像の存在を全単射性に帰着します。"
  Hint (hidden := true) "入力例　`apply (TextII.bijectiveIffInverse TextII.squareOnNonneg).mp`"
  apply (TextII.bijectiveIffInverse TextII.squareOnNonneg).mp
  Hint "第31問の `TextII.squareOnNonnegBijective` が、必要な全単射性を与えます。"
  Hint (hidden := true) "入力例　`exact TextII.squareOnNonnegBijective`"
  exact TextII.squareOnNonnegBijective

NewTheorem TextII.squareOnNonnegBijective TextII.affineLeft TextII.affineRight TextII.oneToTwoLeft TextII.oneToTwoNotRight

Conclusion "
### 証明を振り返る
今回は `TextII.bijectiveIffInverse` の順方向を使ったため、第14問の選択公理による構成を経由しています。一方、非負実数 y を非負の平方根 √y に送る写像を具体的に指定することもできます。二乗してから平方根を取っても、その逆でも元に戻るので、この方法なら原像を選択公理で選ぶ必要はありません。
"
