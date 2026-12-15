import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 27
Title "値の一致は尾部でも維持される"

Introduction "値の一致は尾部でも維持される。仮定とゴールの対応を一つずつ確認しましょう。"

/-- 値の一致は尾部でも維持される。 -/
Statement (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : TextII.ternary (TextII.tailSeq a) = TextII.ternary (TextII.tailSeq b) := by
  Hint "先頭が一致することを取り出します。"
  have hh := TextII.headEq a b h
  Hint "級数を分解し、先頭の等号で書き換えます。"
  rw [TextII.headTail a, TextII.headTail b, hh] at h
  Hint "共通の先頭項を消去して尾部の等号を得ます。"
  linarith

NewTheorem TextII.headEq

Conclusion "証明完了。次の問題でも今回の考え方を利用します。"
