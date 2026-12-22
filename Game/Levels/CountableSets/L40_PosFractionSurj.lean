import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 40
Title "正の有理数への分数写像は全射"

Introduction "
第39問の分子を正の自然数に直し、分母と組にします。二つの正の自然数から分数を作る `TextII.posFraction` で、もとの有理数を復元できるでしょうか。
"

/-- 正の有理数への分数写像は全射。 -/
Statement : Function.Surjective TextII.posFraction := by
  Hint "任意の正の有理数を取ります。"
  Hint (hidden := true) "入力例　`intro r`"
  intro r
  Hint (strict := true) "分子の正値性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`have hn := TextII.posRatNumPos {r}`"
  have hn := TextII.posRatNumPos r
  Hint (strict := true) "分子を自然数に変換しても正です。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < {r}.val.num.toNat := by omega`"
  have hp : 0 < r.val.num.toNat := by omega
  Hint "正性の証明を添えて、分数を作るための二つの正の自然数を渡します。"
  Hint (hidden := true) "入力例　`refine ⟨(⟨{r}.val.num.toNat, {hp}⟩, ⟨{r}.val.den, {r}.val.den_pos⟩), ?_⟩`"
  refine ⟨(⟨r.val.num.toNat, hp⟩, ⟨r.val.den, r.val.den_pos⟩), ?_⟩
  Hint "正の有理数の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "分子と分母の値だけが見える分数の等式に直します。"
  Hint (hidden := true) "入力例　`change ({r}.val.num.toNat : ℚ) / ({r}.val.den : ℚ) = {r}.val`"
  change (r.val.num.toNat : ℚ) / (r.val.den : ℚ) = r.val
  Hint (strict := true) "自然数から整数に戻しても元の分子です。"
  Hint (hidden := true) (strict := true) "入力例　`have hc : ({r}.val.num.toNat : ℤ) = {r}.val.num := Int.toNat_of_nonneg (le_of_lt {hn})`"
  have hc : (r.val.num.toNat : ℤ) = r.val.num := Int.toNat_of_nonneg (le_of_lt hn)
  Hint (strict := true) "有理数に変換しても値は同じです。"
  Hint (hidden := true) (strict := true) "入力例　`have hcq : ({r}.val.num.toNat : ℚ) = ({r}.val.num : ℚ) := by exact_mod_cast {hc}`"
  have hcq : (r.val.num.toNat : ℚ) = (r.val.num : ℚ) := by exact_mod_cast hc
  Hint "分子を元の整数の値に置き換えます。"
  Hint (hidden := true) "入力例　`rw [{hcq}]`"
  rw [hcq]
  Hint "分子と分母から元の有理数が得られます。"
  Hint (hidden := true) "入力例　`exact Rat.num_div_den {r}.val`"
  exact Rat.num_div_den r.val

NewDefinition TextII.posFraction
NewTheorem TextII.posRatNumPos

Conclusion "
### 証明を振り返る
分子が正なので `Int.toNat` による変換で値は変わりません。分母はもとから正です。二つの値を有理数に移して割ると、`Rat.num_div_den` によって元の値が得られます。したがって全射です。
"
