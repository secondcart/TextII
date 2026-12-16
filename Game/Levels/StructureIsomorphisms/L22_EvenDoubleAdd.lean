import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 22
Title "例27.1：2倍する写像は加法を保つ"

Introduction "偶数の加法は閉性を証明した後、instance : Add EvenInt で定義しました。Add だけでは結合性などは仮定されません。"

/-- 例27.1：2倍する写像は加法を保つ。 -/
Statement : TextII.PreservesAdd TextII.evenDouble := by
  Hint "任意の整数二つを取ります。"
  Hint (hidden := true) "入力例：`intro m n`。変数名は画面に合わせてください。"
  intro m n
  Hint "偶数の部分型の等号を値の等号に帰着させます。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "加法と2倍の定義を展開します。"
  Hint (hidden := true) "入力例：`change 2 * (m + n) = 2 * m + 2 * n`。変数名は画面に合わせてください。"
  change 2 * (m + n) = 2 * m + 2 * n
  Hint "分配法則により成立します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring

NewTheorem TextII.evenDoubleBijective

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の整数二つを取ります。 Lean：`intro m n`\n2. 結論を導く定理の前提を新たな目標とする。 偶数の部分型の等号を値の等号に帰着させます。 Lean：`apply Subtype.ext`\n3. 定義上等しい具体的な式に読み替える。 加法と2倍の定義を展開します。 Lean：`change 2 * (m + n) = 2 * m + 2 * n`\n4. 環の演算規則で多項式の等式を確認する。 分配法則により成立します。 Lean：`ring`"
