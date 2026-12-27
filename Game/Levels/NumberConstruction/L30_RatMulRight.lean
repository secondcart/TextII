import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 30
Title "有理数の乗法と第二代表元"

Introduction "
第29問で固定していた第二因子を今度は取り替えます。第一因子のどの二数が係数に現れるでしょうか。
"

/-- 有理数の乗法と第二代表元。 -/
Statement (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p q') := by
  Hint "`{hq}` から第二因子の交差積の等式を取り出します。"
  Hint (hidden := true) "入力例　`rw [TextII.ratRel_iff] at {hq}`"
  rw [TextII.ratRel_iff] at hq
  Hint "積の組を展開し、第一因子が両辺にどう残るかを調べます。"
  Hint (hidden := true) "入力例　`simp only [TextII.ratRel_iff, TextII.ratMulPair]`"
  simp only [TextII.ratRel_iff, TextII.ratMulPair]
  Hint "第一因子の分子と分母の積を仮定に掛けて、目標の等式を作ります。"
  Hint (hidden := true) "入力例　`linear_combination ({p}.1 * {p}.2.val) * {hq}`"
  linear_combination (p.1 * p.2.val) * hq

NewTheorem TextII.ratMulLeft

Conclusion "
### 証明を振り返る
第一因子が a/b なら、第二因子の交差積の等式を ab 倍すればよいと分かりました。これで両側の取り替えがそろいました。
"
