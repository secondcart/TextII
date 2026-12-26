import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 4
Title "整数の例　2 は絞った後も残るか"

Introduction "
−3 以上 3 以下の整数を集めた `TextII.smallInts` から、非負のものだけを残します。2 を調べるには、大小関係をいくつ確かめればよいでしょうか。
"

/-- 整数の例　2 は絞った後も残るか。 -/
Statement : (2 : ℤ) ∈ TextII.nonnegativeSmallInts := by
  Hint "元の範囲には下端と上端があります。そこに非負の条件を加え、所属を不等式の連言で書きましょう。"
  Hint (hidden := true) "入力例　`change (-3 ≤ (2 : ℤ) ∧ 2 ≤ 3) ∧ 0 ≤ 2`"
  change (-3 ≤ (2 : ℤ) ∧ 2 ≤ 3) ∧ 0 ≤ 2
  Hint "三つとも整数の大小比較です。まとめて計算できます。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.smallInts TextII.nonnegativeSmallInts

Conclusion "
### 証明を振り返る
`-3 ≤ 2` と `2 ≤ 3` が元の範囲への所属を、`0 ≤ 2` が追加の条件を表します。三つとも成り立つので 2 は残ります。
"
