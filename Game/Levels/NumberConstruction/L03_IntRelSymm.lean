import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 3
Title "整数の関係：対称性"

Introduction "
組 (a,b) は形式的な差 a−b を表します。自然数の引き算では負の値を表せないので、`rw [TextII.intRel_iff]` で交差和の等式に直します。仮定 h なら末尾に `at h` を付けます。

ここで示すのは `TextII.intRel q p` です。
"

/-- 整数の関係：対称性。 -/
Statement (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel q p := by
  Hint (strict := true) "仮定を交差和の等式にします。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRel_iff] at {h}`"
  rw [TextII.intRel_iff] at h
  Hint (strict := true) "目標の交差和も明示します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRel_iff]`"
  rw [TextII.intRel_iff]
  Hint (strict := true) "線形算術で等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.intRelRefl

Conclusion "
### 紙の証明
組 (a,b) と (c,d) の同値性は a+d = b+c と書ける。この等式を逆向きに読み、和の順を入れ替えれば c+b = d+a となる。これは二つの組を逆にしたときの同値性である。
"
