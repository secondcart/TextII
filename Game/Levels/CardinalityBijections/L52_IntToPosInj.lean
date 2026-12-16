import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 52
Title "整数から正の自然数への単射"

Introduction "
0 以上の整数を奇数番、負の整数を偶数番に送ります。番号の偶奇から元の整数の符号を判定できることがポイントです。

符号化自体の単射性と、自然数への変換によって情報が失われないことを組み合わせます。
"

/-- 整数から正の自然数への単射。 -/
Statement : Function.Injective TextII.intToPos := by
  Hint (strict := true) "出力が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "正の自然数の値を整数に変換した等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h := congrArg (fun x : TextII.PosNat => (x.val : ℤ)) {hab}`"
  have h := congrArg (fun x : TextII.PosNat => (x.val : ℤ)) hab
  Hint (strict := true) "元の整数の符号化の等号に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intToPosCast {a}, TextII.intToPosCast {b}] at {h}`"
  rw [TextII.intToPosCast a, TextII.intToPosCast b] at h
  Hint (strict := true) "目標は `{a} = {b}` です。符号化の単射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.intCodeInj {h}`"
  exact TextII.intCodeInj h

NewTheorem TextII.intToPosCast

Conclusion "
### 紙の証明
正の自然数としての出力が一致したとする。その値を整数で読めば二つの符号が一致する。整数の符号化の単射性から元の二つの整数は等しい。
"
