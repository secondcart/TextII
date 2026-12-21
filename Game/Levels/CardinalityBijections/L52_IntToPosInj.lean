import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 52
Title "整数から正の自然数への単射"

Introduction "
第51問の等式を二つの入力に使いましょう。正の自然数としての出力が一致したとき、第48問の単射性をどのように使えますか。
"

/-- 整数から正の自然数への単射。 -/
Statement : Function.Injective TextII.intToPos := by
  Hint "出力が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "第46問で使った写像を等式の両辺に作用させ、整数に戻しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h := congrArg TextII.posToInt {hab}`"
  have h := congrArg TextII.posToInt hab
  Hint "その写像の定義を開くと、どの等式を使えますか。"
  Hint (hidden := true) "入力例　`unfold TextII.posToInt at {h}`"
  unfold TextII.posToInt at h
  Hint "元の整数の符号化の等号に書き換えます。"
  Hint (hidden := true) "入力例　`rw [TextII.intToPosCast {a}, TextII.intToPosCast {b}] at {h}`"
  rw [TextII.intToPosCast a, TextII.intToPosCast b] at h
  Hint "目標は `{a} = {b}` です。符号化の単射性を使います。"
  Hint (hidden := true) "入力例　`exact TextII.intCodeInj {h}`"
  exact TextII.intCodeInj h

NewTheorem TextII.intToPosCast

Conclusion "
### 紙の証明
二つの出力に第46問の写像を作用させると、整数としても同じ値です。第51問によって二つの整数の符号化が一致します。第48問から元の整数も等しいので、正の自然数への写像は単射です。
"
