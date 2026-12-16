import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 22
Title "2倍する写像は加法を保つ"

Introduction "
偶数の加法は閉性を証明した後、instance : Add EvenInt で定義しました。Add だけでは結合性などは仮定されません。
"

/-- 2倍する写像は加法を保つ。 -/
Statement : TextII.PreservesAdd TextII.evenDouble := by
  Hint (strict := true) "任意の整数二つを取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro m n`"
  intro m n
  Hint (strict := true) "偶数の部分型の等号を値の等号に帰着させます。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "加法と2倍の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 2 * ({m} + {n}) = 2 * {m} + 2 * {n}`"
  change 2 * (m + n) = 2 * m + 2 * n
  Hint (strict := true) "分配法則により成立します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

NewTheorem TextII.evenDoubleBijective

Conclusion "
### 証明を振り返る
2(m + n) = 2m + 2n なので、二数を足してから写しても、先に写してから足しても一致します。これが加法を保つという条件です。
"
