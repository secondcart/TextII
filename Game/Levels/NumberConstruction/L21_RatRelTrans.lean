import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 21
Title "有理数の関係：非零分母による消去"

Introduction "
三つの分数 a/b、c/d、e/f で ad = bc と cf = de が分かっています。両端について af = be を得るには、どの分母を消す必要がありますか。

`apply mul_right_cancel₀ hd` は `hd : d ≠ 0` を使い、両辺に d を掛けた等式を新しい目標にします。
"

/-- 有理数の関係：非零分母による消去。 -/
Statement (p q r : TextII.RatPair) (hp : TextII.ratRel p q) (hq : TextII.ratRel q r) : TextII.ratRel p r := by
  Hint "`{hp}` を最初の二組の交差積に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.ratRel_iff] at {hp}`"
  rw [TextII.ratRel_iff] at hp
  Hint "`{hq}` にも同じ補題を使い、中央の分子が両式のどこにあるかを見ます。"
  Hint (hidden := true) "入力例　`rw [TextII.ratRel_iff] at {hq}`"
  rw [TextII.ratRel_iff] at hq
  Hint "両端の組の関係も、積の等号に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.ratRel_iff]`"
  rw [TextII.ratRel_iff]
  Hint "中央の分母は非零です。いったん目標の両辺にこの分母を掛けます。"
  Hint (hidden := true) "入力例　`apply mul_right_cancel₀ {q}.2.property`"
  apply mul_right_cancel₀ q.2.property
  Hint "最初の等式に最後の分母を、次の等式に最初の分母を掛けて足すと、中央の分子を含む項が消えます。"
  Hint (hidden := true) "入力例　`linear_combination {r}.2.val * {hp} + {p}.2.val * {hq}`"
  linear_combination r.2.val * hp + p.2.val * hq

NewTheorem TextII.ratRelSymm mul_right_cancel₀

Conclusion "
### 証明を振り返る
ad = bc を f 倍し、cf = de を b 倍すると adf = bcf = bde です。ここで d ≠ 0 を使って d を消せば af = be となります。分母の条件が推移性を支えています。
"
