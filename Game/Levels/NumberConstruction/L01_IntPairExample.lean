import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 1
Title "形式的な差の同値性"

Introduction "
組 (3, 1) と (5, 3) は、どのように比べれば同じ差を表すと分かるでしょうか。

自然数の組 (a, b) に「a から b を引いた数」という意味を持たせます。自然数の引き算は 0 で止まるので、(c, d) と比べるときは、足し算だけで書ける交差和 `a + d = b + c` を使います。
"

/-- 形式的な差の同値性。 -/
Statement : TextII.intRel (3, 1) (5, 3) := by
  Hint "`TextII.intRel_iff` で、片方の第一成分ともう片方の第二成分を足した式に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.intRel_iff]`"
  rw [TextII.intRel_iff]
  Hint "二つの和を計算して比べましょう。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewDefinition TextII.intRel
NewTheorem TextII.intRel_iff

Conclusion "
### 証明を振り返る
交差和は 3 + 3 = 1 + 5 です。どちらの組も 2 を表します。この判定方法は第一成分のほうが小さい場合にも使えます。
"
