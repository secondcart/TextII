import Game.Doc.CoreObjects
import Game.Topics.Connectives

World "Connectives"
Level 2
Title "命題関数と連言"

Introduction "
`TextII.inside` は実数を受け取る命題関数です。`TextII.inside x` は、`x` が開区間 (0, 1) に入ることを表す命題で、`x > 0 ∧ x < 1` と定義されています。

連言を証明するには、左右の条件を両方とも示します。二つの仮定がどちらの条件に当たるかを確かめましょう。
"

/-- 命題関数と連言。 -/
Statement (x : ℝ) (h₀ : x > 0) (h₁ : x < 1) : TextII.inside x := by
  Hint "開区間に入るという条件を、左右の端点との大小関係に戻します。"
  Hint (hidden := true) "入力例　`unfold TextII.inside`"
  unfold TextII.inside
  Hint "下端より大きいことと上端より小さいことを別々に示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "下端の 0 に関する不等式は、最初の仮定です。"
  Hint (hidden := true) "入力例　`exact {h₀}`"
  exact h₀
  Hint "上端の 1 に関する不等式には、もう一つの仮定を使います。"
  Hint (hidden := true) "入力例　`exact {h₁}`"
  exact h₁

NewDefinition TextII.inside And.intro

Conclusion "
### 紙の証明
仮定から `x > 0` と `x < 1` がともに成り立ちます。したがって `x` は開区間 (0, 1) に入ります。

`constructor` は連言の左右を別々のゴールにします。すでに左右の証明があるときは、`unfold TextII.inside` のあとに `exact And.intro h₀ h₁` と入力しても証明できます。`And.intro` は左の証明と右の証明を、この順で受け取って連言の証明を作ります。
"
