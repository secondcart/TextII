import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 31
Title "例17.7：正の偶数への写像は全射"

Introduction "正の偶数の定義から証人を選び、二重の部分型の等号を二回 Subtype.ext で展開します。"

/-- 例17.7：正の偶数への写像は全射。 -/
Statement : Function.Surjective TextII.doubleToEvens := by
  Hint "任意の正の偶数 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "所属証明から二倍する前の正の自然数を取り出します。"
  Hint (hidden := true) "入力例：`rcases y.property with ⟨n, hn⟩`。変数名は画面に合わせてください。"
  rcases y.property with ⟨n, hn⟩
  Hint "n を証人に選びます。"
  Hint (hidden := true) "入力例：`refine ⟨n, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨n, ?_⟩
  Hint "正の偶数としての等号を正の自然数の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "正の自然数としての等号を自然数の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "値の定義を展開します。"
  Hint (hidden := true) "入力例：`change 2 * n.val = y.val.val`。変数名は画面に合わせてください。"
  change 2 * n.val = y.val.val
  Hint "hn の向きを逆にします。"
  Hint (hidden := true) "入力例：`exact hn.symm`。変数名は画面に合わせてください。"
  exact hn.symm

NewTheorem TextII.doubleEvensInjective

Conclusion "正の偶数のすべてに到達します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の正の偶数 y を取ります。 Lean：`intro y`\n2. 仮定を分解し、必要な証人や条件を取り出す。 所属証明から二倍する前の正の自然数を取り出します。 Lean：`rcases y.property with ⟨n, hn⟩`\n3. 現在のゴールに対応する証明操作を行う。 n を証人に選びます。 Lean：`refine ⟨n, ?_⟩`\n4. 結論を導く定理の前提を新たな目標とする。 正の偶数としての等号を正の自然数の等号に帰着します。 Lean：`apply Subtype.ext`\n5. 結論を導く定理の前提を新たな目標とする。 正の自然数としての等号を自然数の等号に帰着します。 Lean：`apply Subtype.ext`\n6. 定義上等しい具体的な式に読み替える。 値の定義を展開します。 Lean：`change 2 * n.val = y.val.val`\n7. 得られた証明を現在の結論に適用する。 hn の向きを逆にします。 Lean：`exact hn.symm`"
