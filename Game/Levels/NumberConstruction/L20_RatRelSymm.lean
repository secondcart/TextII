import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 20
Title "有理数の関係：対称性"

Introduction "
第19問で比較した二つの分数を入れ替えると、交差積の等式の左右はどう変わりますか。

`linear_combination` は、仮定の左辺と右辺の差を指定した係数倍だけ足し、目標の両辺の差と一致するかを確かめます。
"

/-- 有理数の関係：対称性。 -/
Statement (p q : TextII.RatPair) (h : TextII.ratRel p q) : TextII.ratRel q p := by
  Hint "まず仮定 `{h}` の交差積を書き出します。"
  Hint (hidden := true) "入力例　`rw [TextII.ratRel_iff] at {h}`"
  rw [TextII.ratRel_iff] at h
  Hint "比較の順序を逆にした目標でも `TextII.ratRel_iff` を使います。"
  Hint (hidden := true) "入力例　`rw [TextII.ratRel_iff]`"
  rw [TextII.ratRel_iff]
  Hint "目標の左辺から右辺を引くと、仮定での差の何倍になるでしょうか。"
  Hint (hidden := true) "入力例　`linear_combination -{h}`"
  linear_combination -h

NewTactic «linear_combination»
NewTheorem TextII.ratRelRefl

Conclusion "
### 証明を振り返る
ad = bc から cb = da を得ます。各辺の積を並べ替えると、左辺から右辺を引いた式は元の式の −1 倍です。これを `linear_combination -h` と書きました。
"
