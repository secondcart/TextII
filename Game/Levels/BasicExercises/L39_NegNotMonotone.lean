import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 39
Title "符号反転は通常の順序を保たない"

Introduction "
第27回第8問の紙の課題で比べた写像の一つが、`TextII.negEquiv` です。第37問で加法を保ったこの写像は、整数の大小関係も保つでしょうか。
"

/-- 符号反転は通常の順序を保たない。 -/
Statement : ¬ Monotone TextII.negEquiv := by
  Hint "大小関係を保つと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "順序を保つかどうかが分かるように、異なる二つの整数の間の不等式を一つ選びましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h01 : (0 : ℤ) ≤ 1 := by norm_num`"
  have h01 : (0 : ℤ) ≤ 1 := by norm_num
  Hint (strict := true) "その不等式を単調性の仮定に渡し、像の不等式を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have he := {h} {h01}`"
  have he := h h01
  Hint (strict := true) "像の不等式を、具体的な整数の符号を反転した式として読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change -(0 : ℤ) ≤ -1 at {he}`"
  change -(0 : ℤ) ≤ -1 at he
  Hint "数値を計算して、得られた不等式が成り立たないことを示します。"
  Hint (hidden := true) "入力例　`norm_num at {he}`"
  norm_num at he

NewTheorem TextII.negAddIso TextII.negNotMonotone
DisabledTheorem TextII.negNotMonotone

Conclusion "
### 紙の証明
例えば `0 ≤ 1` です。符号反転が単調なら `−0 ≤ −1` となりますが、`0 > −1` なので矛盾します。符号反転は加法を保つ全単射でも、通常の順序を保ちません。どの構造に注目するかで、同じ写像についての答えが変わります。
"
