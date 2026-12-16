import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 27
Title "値の一致は尾部でも維持される"

Introduction "
三進符号で先頭の桁が 0 なら値は左の三分の一、2 なら右の三分の一に入ります。二つの区間のすき間を使って先頭を読み取ります。

途中で `a 0 = b 0` が分かると、どの条件に使えるでしょうか。
"

/-- 値の一致は尾部でも維持される。 -/
Statement (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : TextII.ternary (TextII.tailSeq a) = TextII.ternary (TextII.tailSeq b) := by
  Hint (strict := true) "値が等しいので最初の一桁が等しいと分かります。"
  Hint (hidden := true) (strict := true) "入力例　`have hh := TextII.headEq {a} {b} {h}`"
  have hh := TextII.headEq a b h
  Hint (strict := true) "両方の値を先頭と尾部に分け、先頭をそろえます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.headTail {a}, TextII.headTail {b}, {hh}] at {h}`"
  rw [TextII.headTail a, TextII.headTail b, hh] at h
  Hint (strict := true) "共通の先頭を消去する補題で尾部の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.codingCancelPrefix _ _ _ {h}`"
  exact TextII.codingCancelPrefix _ _ _ h

NewTheorem TextII.headEq TextII.codingCancelPrefix

Conclusion "
### 証明を振り返る
値が等しい二列では先頭の寄与が同じです。両辺からその寄与を引いて 3 倍すると、尾部の値も等しくなります。
"
