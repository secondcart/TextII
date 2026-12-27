import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 29
Title "有理数の乗法と第一代表元"

Introduction "
乗法では通分せず、分子どうしと分母どうしを掛けます。第一因子の取り替えを示す係数は、第26問の加法とどう違いますか。
"

/-- 有理数の乗法と第一代表元。 -/
Statement (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratMulPair p q) (TextII.ratMulPair p' q) := by
  Hint "第一因子について `{hp}` に交差積を表示します。"
  Hint (hidden := true) "入力例　`rw [TextII.ratRel_iff] at {hp}`"
  rw [TextII.ratRel_iff] at hp
  Hint "`TextII.ratMulPair` を開き、固定した第二因子の分子と分母を探します。"
  Hint (hidden := true) "入力例　`simp only [TextII.ratRel_iff, TextII.ratMulPair]`"
  simp only [TextII.ratRel_iff, TextII.ratMulPair]
  Hint "どちらの辺にも第二因子の分子と分母が一度ずつ現れます。その積を係数にします。"
  Hint (hidden := true) "入力例　`linear_combination ({q}.1 * {q}.2.val) * {hp}`"
  linear_combination (q.1 * q.2.val) * hp

NewDefinition TextII.ratMulPair
NewTheorem TextII.ratAddRespect

Conclusion "
### 証明を振り返る
第二因子が c/d なら、第一因子の交差積の等式を cd 倍します。c が 0 の場合にもこの議論が使えます。
"
