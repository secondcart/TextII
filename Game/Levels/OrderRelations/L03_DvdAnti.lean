import Game.Topics.OrderRelations

World "OrderRelations"
Level 3
Title "正の自然数の整除：反対称性"

Introduction "整数上の整除は反対称的ではありませんでしたが、正の自然数では反対称性が成立します。"

/-- 正の自然数の整除：反対称性。表示された命題を証明してください。 -/
Statement : TextII.RelAntisymm TextII.dvdOrder := by
  Hint "互いに割り切れる正の自然数を取ります。"
  Hint (hidden := true) "入力例：`intro a b hab hba`。変数名は画面に合わせてください。"
  intro a b hab hba
  Hint "第一の整除条件を自然数に移します。"
  Hint (hidden := true) "入力例：`change a.val ∣ b.val at hab`。変数名は画面に合わせてください。"
  change a.val ∣ b.val at hab
  Hint "逆向きの整除条件も自然数に移します。"
  Hint (hidden := true) "入力例：`change b.val ∣ a.val at hba`。変数名は画面に合わせてください。"
  change b.val ∣ a.val at hba
  Hint (strict := true) "正の b を a が割るので a の値は b 以下です。"
  Hint (hidden := true) "入力例：`have h1 : a.val ≤ b.val := Nat.le_of_dvd b.property hab`。変数名は画面に合わせてください。"
  have h1 : a.val ≤ b.val := Nat.le_of_dvd b.property hab
  Hint (strict := true) "逆方向にも同じ定理を適用します。"
  Hint (hidden := true) "入力例：`have h2 : b.val ≤ a.val := Nat.le_of_dvd a.property hba`。変数名は画面に合わせてください。"
  have h2 : b.val ≤ a.val := Nat.le_of_dvd a.property hba
  Hint "部分型の等号を値の等号に帰着させます。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "自然数の大小関係の反対称性を使います。"
  Hint (hidden := true) "入力例：`exact le_antisymm h1 h2`。変数名は画面に合わせてください。"
  exact le_antisymm h1 h2

NewTheorem Nat.le_of_dvd Subtype.ext TextII.dvdOrderRefl

Conclusion "正である証明 a.property と b.property が必要です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 互いに割り切れる正の自然数を取ります。 Lean：`intro a b hab hba`\n2. 定義上等しい具体的な式に読み替える。 第一の整除条件を自然数に移します。 Lean：`change a.val ∣ b.val at hab`\n3. 定義上等しい具体的な式に読み替える。 逆向きの整除条件も自然数に移します。 Lean：`change b.val ∣ a.val at hba`\n4. 後で利用する中間結果を証明する。 正の b を a が割るので a の値は b 以下です。 Lean：`have h1 : a.val ≤ b.val := Nat.le_of_dvd b.property hab`\n5. 後で利用する中間結果を証明する。 逆方向にも同じ定理を適用します。 Lean：`have h2 : b.val ≤ a.val := Nat.le_of_dvd a.property hba`\n6. 結論を導く定理の前提を新たな目標とする。 部分型の等号を値の等号に帰着させます。 Lean：`apply Subtype.ext`\n7. 得られた証明を現在の結論に適用する。 自然数の大小関係の反対称性を使います。 Lean：`exact le_antisymm h1 h2`"
