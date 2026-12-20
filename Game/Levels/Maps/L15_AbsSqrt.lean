import Game.Doc.Support
import Game.Topics.Maps

World "Maps"
Level 15
Title "式が異なっても等しい写像"

Introduction "
実数を二乗してから平方根を取ると、負の入力はどうなりますか。`fun x : ℝ => …` は x に式の値を返す関数です。第10問の外延性で、二つの式が同じ写像を表すか確かめましょう。
"

/-- 式が異なっても等しい写像。 -/
Statement : (fun x : ℝ => |x|) = (fun x : ℝ => Real.sqrt (x ^ 2)) := by
  Hint "任意の実数 x で値を比較します。"
  Hint (hidden := true) "入力例　`funext x`"
  funext x
  Hint "任意の実数で使える平方根の定理を探し、ゴールと等号の向きを比べてください。"
  Hint (hidden := true) "入力例　`exact Eq.symm (Real.sqrt_sq_eq_abs {x})`"
  exact Eq.symm (Real.sqrt_sq_eq_abs x)

NewTheorem Real.sqrt_sq_eq_abs Eq.symm

-- GameServer checks the last identifier of (…).symm separately, even for Equiv.symm.
-- Keep existing solutions usable without adding a second, unqualified inventory entry.
run_cmd GameServer.modifyCurLevel fun level => pure { level with
  theorems := { level.theorems with
    new := level.theorems.new.push `symm
    hidden := level.theorems.hidden.push `symm } }

Conclusion "
### 証明を振り返る
実数 x の二乗の平方根は `|x|` です。`Real.sqrt_sq_eq_abs x` の等号はゴールと向きが逆なので、`Eq.symm` で左右を入れ替えました。`(Real.sqrt_sq_eq_abs x).symm` と書いても同じです。
"
