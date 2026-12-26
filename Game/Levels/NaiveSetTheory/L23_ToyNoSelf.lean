import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 23
Title "二対象の模型　自己所属を調べる"

Introduction "
第22問では左右に異なる値を置きました。同じ値を置いても、所属の二条件をともに満たせますか。
"

/-- 二対象の模型　自己所属を調べる。 -/
Statement (x : Bool) : ¬ TextII.toyMem x x := by
  Hint "`{x}` の値は二通りです。それぞれについて `TextII.toyMem` を開き、等式を簡約しましょう。"
  Hint (hidden := true) "入力例　`cases {x} <;> simp [TextII.toyMem]`"
  cases x <;> simp [TextII.toyMem]

NewTheorem TextII.toyNoSelf
DisabledTheorem TextII.toyNoSelf

Conclusion "
### 証明を振り返る
`x = false` なら右側の条件、`x = true` なら左側の条件が破れます。`cases x` は `Bool` の二つの値を調べる操作です。任意の命題に排中律を適用する必要はありません。
"
