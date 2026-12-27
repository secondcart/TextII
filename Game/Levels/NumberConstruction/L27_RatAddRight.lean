import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 27
Title "有理数の加法と第二代表元"

Introduction "
第26問と逆に第二項だけを取り替えます。今度はどちらの分母が二つの和に共通しますか。
"

/-- 有理数の加法と第二代表元。 -/
Statement (p q q' : TextII.RatPair) (hq : TextII.ratRel q q') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p q') := by
  Hint "第二項の分数どうしの関係 `{hq}` を交差積で表します。"
  Hint (hidden := true) "入力例　`rw [TextII.ratRel_iff] at {hq}`"
  rw [TextII.ratRel_iff] at hq
  Hint "和の分子と分母を開き、固定した第一項に由来する部分を見つけます。"
  Hint (hidden := true) "入力例　`simp only [TextII.ratRel_iff, TextII.ratAddPair]`"
  simp only [TextII.ratRel_iff, TextII.ratAddPair]
  Hint "第26問と同じ考え方で、固定している分母の平方を係数に使います。"
  Hint (hidden := true) "入力例　`linear_combination ({p}.2.val ^ 2) * {hq}`"
  linear_combination (p.2.val ^ 2) * hq

NewTheorem TextII.ratAddLeft

Conclusion "
### 証明を振り返る
第一項の分母を b とすると、第二項の交差積の等式を b² 倍すれば十分です。これで左右どちらの項も別々に取り替えられます。
"
