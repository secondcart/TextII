import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 24
Title "偶数から整数への逆写像も加法を保つ"

Introduction "偶数から整数への逆写像も加法を保つ。定義と既習の定理を一つずつ使いましょう。"

/-- 偶数から整数への逆写像も加法を保つ。 -/
Statement : TextII.PreservesAdd TextII.evenEquiv.symm := by
  Hint "一般の逆写像の定理を適用します。"
  Hint (hidden := true) "入力例：`apply TextII.inversePreservesAdd`。変数名は画面に合わせてください。"
  apply TextII.inversePreservesAdd
  Hint "正方向は2倍写像です。"
  Hint (hidden := true) "入力例：`change TextII.PreservesAdd TextII.evenDouble`。変数名は画面に合わせてください。"
  change TextII.PreservesAdd TextII.evenDouble
  Hint "証明済みの加法保存を使います。"
  Hint (hidden := true) "入力例：`exact TextII.evenDoubleAdd`。変数名は画面に合わせてください。"
  exact TextII.evenDoubleAdd

NewDefinition TextII.evenEquiv
NewTheorem TextII.inversePreservesAdd

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 一般の逆写像の定理を適用します。 Lean：`apply TextII.inversePreservesAdd`\n2. 定義上等しい具体的な式に読み替える。 正方向は2倍写像です。 Lean：`change TextII.PreservesAdd TextII.evenDouble`\n3. 得られた証明を現在の結論に適用する。 証明済みの加法保存を使います。 Lean：`exact TextII.evenDoubleAdd`"
