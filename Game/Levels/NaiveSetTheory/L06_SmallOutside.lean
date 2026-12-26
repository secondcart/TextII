import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 6
Title "整数の例　4 が残らない理由"

Introduction "
4 は第5問の −2 と同じ理由で除かれるでしょうか。非負の条件だけで判断できるか考えてみましょう。
"

/-- 整数の例　4 が残らない理由。 -/
Statement : (4 : ℤ) ∉ TextII.nonnegativeSmallInts := by
  Hint "第5問と同じ形で、範囲と追加条件を合わせた連言を否定します。"
  Hint (hidden := true) "入力例　`change ¬ ((-3 ≤ (4 : ℤ) ∧ 4 ≤ 3) ∧ 0 ≤ 4)`"
  change ¬ ((-3 ≤ (4 : ℤ) ∧ 4 ≤ 3) ∧ 0 ≤ 4)
  Hint "下端・上端・0 と比べて、どの不等式が破れるかを確かめましょう。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
4 は非負ですが、上端の 3 を超えます。第5問とは違って、絞り込む前から範囲の外にいました。
"
