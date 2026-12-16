import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 19
Title "整数から偶数全体への単射性"

Introduction "整数から偶数全体への単射性。定義と既習の定理を一つずつ使いましょう。"

/-- 整数から偶数全体への単射性。 -/
Statement : Function.Injective TextII.evenDouble := by
  Hint "二つの出力が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro m n h`。変数名は画面に合わせてください。"
  intro m n h
  Hint (strict := true) "部分型の値を取る関数の定義域を明示して等号を得ます。"
  Hint (hidden := true) "入力例：`have hv := congrArg (fun z : TextII.EvenInt => z.val) h`。変数名は画面に合わせてください。"
  have hv := congrArg (fun z : TextII.EvenInt => z.val) h
  Hint "2倍する写像の定義を展開します。"
  Hint (hidden := true) "入力例：`change 2 * m = 2 * n at hv`。変数名は画面に合わせてください。"
  change 2 * m = 2 * n at hv
  Hint "2倍が等しければ元も等しいです。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewDefinition TextII.evenDouble
NewTheorem TextII.evenAddClosed

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの出力が等しいと仮定します。 Lean：`intro m n h`\n2. 後で利用する中間結果を証明する。 部分型の値を取る関数の定義域を明示して等号を得ます。 Lean：`have hv := congrArg (fun z : TextII.EvenInt => z.val) h`\n3. 定義上等しい具体的な式に読み替える。 2倍する写像の定義を展開します。 Lean：`change 2 * m = 2 * n at hv`\n4. 整数・自然数の線形算術を確認する。 2倍が等しければ元も等しいです。 Lean：`omega`"
