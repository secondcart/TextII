import Game.Doc.Support
import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 2
Title "整数の関係：反射性"

Introduction "
第1問の交差和で、左右に同じ組を置くと何が変わりますか。

`TextII.IntPair` は自然数の組の型です。組 `p` の第一成分を `p.1`、第二成分を `p.2` と書きます。
"

/-- 整数の関係：反射性。 -/
Statement (p : TextII.IntPair) : TextII.intRel p p := by
  Hint "同じ組を二度使っても、交差和に直す手順は第1問と同じです。"
  Hint (hidden := true) "入力例　`rw [TextII.intRel_iff]`"
  rw [TextII.intRel_iff]
  Hint "左右で二項の順序だけが違います。自然数の加法のどの法則が使えますか。"
  Hint (hidden := true) "入力例　`exact Nat.add_comm {p}.1 {p}.2`"
  exact Nat.add_comm p.1 p.2

NewDefinition TextII.IntPair
NewTheorem TextII.intPairExample Nat.add_comm

Conclusion "
### 証明を振り返る
`p.1 + p.2 = p.2 + p.1` は加法の交換法則です。これで、どの組も自分自身と同値だと分かります。
"
