import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 27
Title "値の一致は尾部でも維持される"

Introduction "
先頭が同じだと分かったら、二つの尾部についても三進級数の値を比較できるでしょうか。

第22問の分解式を等号の両側に使うと、第26問の結果でどの項をそろえられますか。
"

/-- 値の一致は尾部でも維持される。 -/
Statement (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : TextII.ternary (TextII.tailSeq a) = TextII.ternary (TextII.tailSeq b) := by
  Hint (strict := true) "値が等しいので最初の一桁が等しいと分かります。"
  Hint (hidden := true) (strict := true) "入力例　`have hh := TextII.headEq {a} {b} {h}`"
  have hh := TextII.headEq a b h
  Hint "両方の値を先頭と尾部に分け、先頭をそろえます。"
  Hint (hidden := true) "入力例　`rw [TextII.headTail {a}, TextII.headTail {b}, {hh}] at {h}`"
  rw [TextII.headTail a, TextII.headTail b, hh] at h
  Hint "共通の先頭を消去する補題で尾部の等号を得ます。"
  Hint (hidden := true) "入力例　`exact TextII.codingCancelPrefix _ _ _ {h}`"
  exact TextII.codingCancelPrefix _ _ _ h

NewTheorem TextII.headEq TextII.codingCancelPrefix

Conclusion "
### 証明を振り返る
共通の先頭の寄与を引くと、二つの尾部の値をそれぞれ 1/3 倍したものが等しくなります。両辺を 3 倍すれば尾部の値も一致します。
"
