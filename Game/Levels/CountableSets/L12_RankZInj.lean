import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 12
Title "整数の番号付けは単射"

Introduction "
正と非正の二つの式から同じ番号が出ることはあるでしょうか。まず自然数に直す前の整数の式で、符号の組合せごとに調べます。
"

/-- 整数の番号付けは単射。 -/
Statement : Function.Injective TextII.intRankZ := by
  Hint "二つの番号が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "aの符号で分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases ha : 0 < {a}`"
  by_cases ha : 0 < a
  Hint (strict := true) "bの符号で分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hb : 0 < {b}`"
  by_cases hb : 0 < b
  Hint "両方正なら一次式を比較します。"
  Hint (hidden := true) "入力例　`simp only [TextII.intRankZ, ite_eq_left {ha}, ite_eq_left {hb}] at {hab}`"
  simp only [TextII.intRankZ, ite_eq_left ha, ite_eq_left hb] at hab
  Hint "整数の一次式の等号から入力の等号を得ます。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "一方が正、他方が非正の場合です。"
  Hint (hidden := true) "入力例　`simp only [TextII.intRankZ, ite_eq_left {ha}, ite_eq_right {hb}] at {hab}`"
  simp only [TextII.intRankZ, ite_eq_left ha, ite_eq_right hb] at hab
  Hint "奇数と偶数の一致は不可能です。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint (strict := true) "aが非正の場合についてbの符号を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hb : 0 < {b}`"
  by_cases hb : 0 < b
  Hint "偶数と奇数の等号になります。"
  Hint (hidden := true) "入力例　`simp only [TextII.intRankZ, ite_eq_right {ha}, ite_eq_left {hb}] at {hab}`"
  simp only [TextII.intRankZ, ite_eq_right ha, ite_eq_left hb] at hab
  Hint "奇偶の矛盾を確認します。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "両方非正の場合は-2倍の等号です。"
  Hint (hidden := true) "入力例　`simp only [TextII.intRankZ, ite_eq_right {ha}, ite_eq_right {hb}] at {hab}`"
  simp only [TextII.intRankZ, ite_eq_right ha, ite_eq_right hb] at hab
  Hint "入力の等号を得ます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.intRankCast

Conclusion "
### 証明を振り返る
正の入力からは奇数、0 以下の入力からは偶数が出るため、異なる枝では一致しません。同じ枝なら両辺から共通の項を消して元の整数が一致します。
"
