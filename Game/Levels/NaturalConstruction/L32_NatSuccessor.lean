import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 32
Title "教材用モデル：後者の所属条件"

Introduction "
後者の等式から元の等式を導きます。元が異なると仮定したまま、どちらの元も相手の後者に入るという条件を使ってみましょう。

式を整理して `y < x.succ ↔ y < x ∨ y = x` という形で考えてみましょう。
"

/-- 教材用モデル：後者の所属条件。 -/
Statement : TextII.SuccMapSpec TextII.natMem Nat.succ := by
  Hint (strict := true) "任意の自然数 x と y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x y`"
  intro x y
  Hint (strict := true) "所属条件を大小関係で表します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {y} < Nat.succ {x} ↔ {y} < {x} ∨ {y} = {x}`"
  change y < Nat.succ x ↔ y < x ∨ y = x
  Hint (strict := true) "自然数の順序に関する同値を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.natEmpty

Conclusion "
### 証明を振り返る
m < n + 1 は m < n または m = n と同値です。これはもとの元に n 自身を加えて後者を作るという規則に一致します。
"
