import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 52
Title "演習18.5-B：整数から正の自然数への単射"

Introduction "符号化自体の単射性と、自然数への変換によって情報が失われないことを組み合わせます。"

/-- 演習18.5-B：整数から正の自然数への単射。 -/
Statement : Function.Injective TextII.intToPos := by
  Hint "出力が等しいと仮定します。"
  intro a b hab
  Hint "正の自然数の値を整数に変換した等号を得ます。"
  have h := congrArg (fun x : TextII.PosNat => (x.val : ℤ)) hab
  Hint "変換した値を明示します。"
  change ((TextII.intToPos a).val : ℤ) = ((TextII.intToPos b).val : ℤ) at h
  Hint "元の整数の符号化の等号に書き換えます。"
  rw [TextII.intToPosCast a, TextII.intToPosCast b] at h
  Hint "符号化の単射性を使います。"
  exact TextII.intCodeInj h

NewTheorem TextII.intToPosCast

Conclusion "ここで証明した内容を次の問題でも利用します。"
