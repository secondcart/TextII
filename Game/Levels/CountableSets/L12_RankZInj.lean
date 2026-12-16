import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 12
Title "整数の番号付けは単射"

Introduction "
正の整数 z に奇数 2z−1、0 以下の整数 z に偶数 −2z を割り当てます。番号 0, 1, 2, 3 に対応する整数を紙に並べてみましょう。

二つの入力に対して出力が等しいと仮定します。出力のどの情報から元の入力を復元できるでしょうか。
"

/-- 整数の番号付けは単射。 -/
Statement : Function.Injective TextII.intRankZ := by
  Hint (strict := true) "二つの番号が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "aの符号で分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases ha : 0 < {a}`"
  by_cases ha : 0 < a
  Hint (strict := true) "bの符号で分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hb : 0 < {b}`"
  by_cases hb : 0 < b
  Hint (strict := true) "両方正なら一次式を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.intRankZ, ite_eq_left {ha}, ite_eq_left {hb}] at {hab}`"
  simp only [TextII.intRankZ, ite_eq_left ha, ite_eq_left hb] at hab
  Hint (strict := true) "整数の一次式の等号から入力の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "一方が正、他方が非正の場合です。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.intRankZ, ite_eq_left {ha}, ite_eq_right {hb}] at {hab}`"
  simp only [TextII.intRankZ, ite_eq_left ha, ite_eq_right hb] at hab
  Hint (strict := true) "奇数と偶数の一致は不可能です。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "aが非正の場合についてbの符号を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hb : 0 < {b}`"
  by_cases hb : 0 < b
  Hint (strict := true) "偶数と奇数の等号になります。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.intRankZ, ite_eq_right {ha}, ite_eq_left {hb}] at {hab}`"
  simp only [TextII.intRankZ, ite_eq_right ha, ite_eq_left hb] at hab
  Hint (strict := true) "奇偶の矛盾を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "両方非正の場合は-2倍の等号です。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.intRankZ, ite_eq_right {ha}, ite_eq_right {hb}] at {hab}`"
  simp only [TextII.intRankZ, ite_eq_right ha, ite_eq_right hb] at hab
  Hint (strict := true) "入力の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.intRankCast

Conclusion "
### 証明を振り返る
正の整数の番号は奇数、0 以下の整数の番号は偶数です。異なる枝の衝突はなく、同じ枝では一次式から元の整数が決まります。
"
