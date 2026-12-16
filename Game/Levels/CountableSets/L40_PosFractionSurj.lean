import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 40
Title "正の有理数への分数写像は全射"

Introduction "
有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

途中で `0 < (↑r).num` が分かると、どの条件に使えるでしょうか。
"

/-- 正の有理数への分数写像は全射。 -/
Statement : Function.Surjective TextII.posFraction := by
  Hint (strict := true) "任意の正の有理数を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro r`"
  intro r
  Hint (strict := true) "分子の正値性を利用します。途中で使う `0 < (↑{r}).num` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn := TextII.posRatNumPos {r}`"
  have hn := TextII.posRatNumPos r
  Hint (strict := true) "分子を自然数に変換しても正です。途中で使う `0 < (↑{r}).num.toNat` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < {r}.val.num.toNat := by omega`"
  have hp : 0 < r.val.num.toNat := by omega
  Hint (strict := true) "分子と分母の組を証人に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨(⟨{r}.val.num.toNat, {hp}⟩, ⟨{r}.val.den, {r}.val.den_pos⟩), ?_⟩`"
  refine ⟨(⟨r.val.num.toNat, hp⟩, ⟨r.val.den, r.val.den_pos⟩), ?_⟩
  Hint (strict := true) "正の有理数の等号を値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "分数写像の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change ({r}.val.num.toNat : ℚ) / ({r}.val.den : ℚ) = {r}.val`"
  change (r.val.num.toNat : ℚ) / (r.val.den : ℚ) = r.val
  Hint (strict := true) "自然数から整数に戻しても元の分子です。途中で使う `↑(↑{r}).num.toNat = (↑{r}).num` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hc : ({r}.val.num.toNat : ℤ) = {r}.val.num := Int.toNat_of_nonneg (le_of_lt {hn})`"
  have hc : (r.val.num.toNat : ℤ) = r.val.num := Int.toNat_of_nonneg (le_of_lt hn)
  Hint (strict := true) "有理数に変換しても値は同じです。途中で使う `↑(↑{r}).num.toNat = ↑(↑{r}).num` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hcq : ({r}.val.num.toNat : ℚ) = ({r}.val.num : ℚ) := by exact_mod_cast {hc}`"
  have hcq : (r.val.num.toNat : ℚ) = (r.val.num : ℚ) := by exact_mod_cast hc
  Hint (strict := true) "分子を元の整数の値に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hcq}]`"
  rw [hcq]
  Hint (strict := true) "分子と分母から元の有理数が得られます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Rat.num_div_den {r}.val`"
  exact Rat.num_div_den r.val

NewDefinition TextII.posFraction
NewTheorem TextII.posRatNumPos

Conclusion "
### 証明を振り返る
正の有理数は正の分子と正の分母を持ちます。これらを組にして分数写像に入れれば、指定された値を復元できます。
"
