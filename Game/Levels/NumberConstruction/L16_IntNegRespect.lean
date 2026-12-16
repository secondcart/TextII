import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 16
Title "符号の反転も代表元によらない"

Introduction "
(a−b)(c−d) の正の項を第一成分に、負の項の大きさを第二成分に集めます。積を展開して交差和でまとめた補題 `TextII.intMul_balance` が使えます。

ここで示すのは `TextII.intRel (p.2, p.1) (q.2, q.1)` です。
"

/-- 符号の反転も代表元によらない。 -/
Statement (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.intRel (p.2, p.1) (q.2, q.1) := by
  Hint (strict := true) "交差和の仮定を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRel_iff] at {h}`"
  rw [TextII.intRel_iff] at h
  Hint (strict := true) "符号反転後の交差和です。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRel_iff]`"
  rw [TextII.intRel_iff]
  Hint (strict := true) "等号を反転させます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.symm`"
  exact h.symm

NewTheorem TextII.intMulMk

Conclusion "
### 証明を振り返る
二成分を入れ替えると交差和の等式の左右も入れ替わります。もとの等式を逆向きに読めるため、符号の反転は代表元に依存しません。
"
