import Game.Topics.Bijections

World "Bijections"
Level 2
Title "一次写像は単射"

Introduction "
affine は実数を 2x+1 に対応させる写像です。出力の等号から入力の等号を導きます。
"

/-- 一次写像は単射。 -/
Statement : Function.Injective TextII.affine := by
  Hint (strict := true) "任意の実数 a, b と affine a = affine b を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "一次写像の定義を仮定に展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 2 * {a} + 1 = 2 * {b} + 1 at {hab}`"
  change 2 * a + 1 = 2 * b + 1 at hab
  Hint (strict := true) "一次式の等号から {a} = {b} を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewDefinition TextII.affine

Conclusion "
### 証明を振り返る
2a + 1 = 2b + 1 の両辺から 1 を引き、0 でない 2 で割れば a = b です。これで異なる実数が同じ値に写らないと分かります。
"
