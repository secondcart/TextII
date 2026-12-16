import Game.Doc.Support
import Game.Topics.Maps

World "Maps"
Level 15
Title "式が異なっても等しい写像"

Introduction "
二つの写像を比較するときは同一の入力を、値域を調べるときは与えられた出力を出発点にします。

実数の絶対値と平方の平方根は同じ値を返します。外延性により二つの写像の等号を示します。
"

/-- 式が異なっても等しい写像。 -/
Statement : (fun x : ℝ => |x|) = (fun x : ℝ => Real.sqrt (x ^ 2)) := by
  Hint (strict := true) "任意の実数 x で値を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`funext x`"
  funext x
  Hint (strict := true) "平方根の定理の等号を逆向きに使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact (Real.sqrt_sq_eq_abs {x}).symm`"
  exact (Real.sqrt_sq_eq_abs x).symm

NewTheorem Real.sqrt_sq_eq_abs «symm»

Conclusion "
### 証明を振り返る
x² の平方根は必ず非負なので、x が負のときにも成り立つ式は √(x²) = |x| です。各点での等式から写像が一致します。
"
