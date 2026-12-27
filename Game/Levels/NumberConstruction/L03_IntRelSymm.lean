import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 3
Title "整数の関係：対称性"

Introduction "
組を比べる順序を逆にしたとき、二つの交差和はどう入れ替わりますか。

仮定 `h` を書き換えるときは `rw [TextII.intRel_iff] at h` と書きます。`at h` を外すと目標のほうが変わります。
"

/-- 整数の関係：対称性。 -/
Statement (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel q p := by
  Hint "まず `{h}` のほうで、二つの組の同値性を交差和に直しましょう。"
  Hint (hidden := true) "入力例　`rw [TextII.intRel_iff] at {h}`"
  rw [TextII.intRel_iff] at h
  Hint "次に目標の交差和を書き、仮定の左右と比べます。"
  Hint (hidden := true) "入力例　`rw [TextII.intRel_iff]`"
  rw [TextII.intRel_iff]
  Hint "左右と足す順番を入れ替えた等式です。自然数の線形算術で確かめます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.intRelRefl

Conclusion "
### 紙の証明
(a, b) と (c, d) が同値なら a + d = b + c です。等号の向きを逆にし、各辺で足す順番を替えると c + b = d + a です。これは (c, d) と (a, b) が同値であることを表します。
"
