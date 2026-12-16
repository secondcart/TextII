import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 52
Title "演習18.5-B：整数から正の自然数への単射"

Introduction "符号化自体の単射性と、自然数への変換によって情報が失われないことを組み合わせます。"

/-- 演習18.5-B：整数から正の自然数への単射。 -/
Statement : Function.Injective TextII.intToPos := by
  Hint "出力が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint (strict := true) "正の自然数の値を整数に変換した等号を得ます。"
  Hint (hidden := true) "入力例：`have h := congrArg (fun x : TextII.PosNat => (x.val : ℤ)) hab`。変数名は画面に合わせてください。"
  have h := congrArg (fun x : TextII.PosNat => (x.val : ℤ)) hab
  Hint "変換した値を明示します。"
  Hint (hidden := true) "入力例：`change ((TextII.intToPos a).val : ℤ) = ((TextII.intToPos b).val : ℤ) at h`。変数名は画面に合わせてください。"
  change ((TextII.intToPos a).val : ℤ) = ((TextII.intToPos b).val : ℤ) at h
  Hint "元の整数の符号化の等号に書き換えます。"
  Hint (hidden := true) "入力例：`rw [TextII.intToPosCast a, TextII.intToPosCast b] at h`。変数名は画面に合わせてください。"
  rw [TextII.intToPosCast a, TextII.intToPosCast b] at h
  Hint "符号化の単射性を使います。"
  Hint (hidden := true) "入力例：`exact TextII.intCodeInj h`。変数名は画面に合わせてください。"
  exact TextII.intCodeInj h

NewTheorem TextII.intToPosCast

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 出力が等しいと仮定します。 Lean：`intro a b hab`\n2. 後で利用する中間結果を証明する。 正の自然数の値を整数に変換した等号を得ます。 Lean：`have h := congrArg (fun x : TextII.PosNat => (x.val : ℤ)) hab`\n3. 定義上等しい具体的な式に読み替える。 変換した値を明示します。 Lean：`change ((TextII.intToPos a).val : ℤ) = ((TextII.intToPos b).val : ℤ) at h`\n4. 等式または同値を用いて書き換える。 元の整数の符号化の等号に書き換えます。 Lean：`rw [TextII.intToPosCast a, TextII.intToPosCast b] at h`\n5. 得られた証明を現在の結論に適用する。 符号化の単射性を使います。 Lean：`exact TextII.intCodeInj h`"
