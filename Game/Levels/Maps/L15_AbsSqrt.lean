import Game.Topics.Maps

World "Maps"
Level 15
Title "式が異なっても等しい写像"

Introduction "実数の絶対値と平方の平方根は同じ値を返します。外延性により二つの写像の等号を示します。"

/-- 式が異なっても等しい写像。表示された命題を証明してください。 -/
Statement : (fun x : ℝ => |x|) = (fun x : ℝ => Real.sqrt (x ^ 2)) := by
  Hint "任意の実数 x で値を比較します。"
  Hint (hidden := true) "入力例：`funext x`。変数名は画面に合わせてください。"
  funext x
  Hint "平方根の定理の等号を逆向きに使います。"
  Hint (hidden := true) "入力例：`exact (Real.sqrt_sq_eq_abs x).symm`。変数名は画面に合わせてください。"
  exact (Real.sqrt_sq_eq_abs x).symm

NewTheorem Real.sqrt_sq_eq_abs

Conclusion "写像の等号は式の見た目ではなく、各入力の値で決まります。\n\n### 証明の流れとLeanの対応\n1. 任意の入力での値の一致を示す。 任意の実数 x で値を比較します。 Lean：`funext x`\n2. 得られた証明を現在の結論に適用する。 平方根の定理の等号を逆向きに使います。 Lean：`exact (Real.sqrt_sq_eq_abs x).symm`"
