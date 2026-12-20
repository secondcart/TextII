import Game.Topics.Bijections

World "Bijections"
Level 2
Title "一次写像は単射"

Introduction "
実数を 2 倍して 1 を足す写像 `TextII.affine` で、違う入力が同じ出力になるでしょうか。二つの出力を等しいと置き、入力の間にどんな関係があるか調べます。
"

/-- 一次写像は単射。 -/
Statement : Function.Injective TextII.affine := by
  Hint "任意の実数 a, b と `affine a = affine b` を仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint "仮定 {hab} を、二つの一次式が等しいという形で書いてみましょう。"
  Hint (hidden := true) "入力例　`change 2 * {a} + 1 = 2 * {b} + 1 at {hab}`"
  change 2 * a + 1 = 2 * b + 1 at hab
  Hint "一次式の等号から {a} = {b} を導きます。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewDefinition TextII.affine

Conclusion "
### 証明を振り返る
2a + 1 = 2b + 1 の両辺から 1 を引き、0 でない 2 で割れば a = b です。これで異なる実数が同じ値に写らないと分かります。
"
