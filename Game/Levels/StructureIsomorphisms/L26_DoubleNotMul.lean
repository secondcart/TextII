import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 26
Title "演習27.2(2)：2倍する写像は乗法を保たない"

Introduction "演習27.2(2)：2倍する写像は乗法を保たない。定義と既習の定理を一つずつ使いましょう。"

/-- 演習27.2(2)：2倍する写像は乗法を保たない。 -/
Statement : ¬ (∀ m n : ℤ, (TextII.evenDouble (m * n)).val = (TextII.evenDouble m).val * (TextII.evenDouble n).val) := by
  Hint "乗法を保つと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "1と1を代入します。"
  Hint (hidden := true) "入力例：`have he := h 1 1`。変数名は画面に合わせてください。"
  have he := h 1 1
  Hint "2倍の定義を展開します。"
  Hint (hidden := true) "入力例：`change (2 : ℤ) * (1 * 1) = (2 * 1) * (2 * 1) at he`。変数名は画面に合わせてください。"
  change (2 : ℤ) * (1 * 1) = (2 * 1) * (2 * 1) at he
  Hint "2と4の等号は矛盾です。"
  Hint (hidden := true) "入力例：`norm_num at he`。変数名は画面に合わせてください。"
  norm_num at he

NewTheorem TextII.evenAddIsoMap

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 乗法を保つと仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 1と1を代入します。 Lean：`have he := h 1 1`\n3. 定義上等しい具体的な式に読み替える。 2倍の定義を展開します。 Lean：`change (2 : ℤ) * (1 * 1) = (2 * 1) * (2 * 1) at he`\n4. 具体的な数値を計算する。 2と4の等号は矛盾です。 Lean：`norm_num at he`"
