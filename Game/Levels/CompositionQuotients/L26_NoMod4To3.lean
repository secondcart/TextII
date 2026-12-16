import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 26
Title "例16.5：指定された法4から法3への写像は存在しない"

Introduction "法4から法3への写像すべてが存在しないのではなく、同じ整数の代表元を対応させる指定の式が不可能です。"

/-- 例16.5：指定された法4から法3への写像は存在しない。 -/
Statement : ¬ ∃ F : TextII.Mod 4 → TextII.Mod 3, ∀ n : ℤ, F (TextII.qmod 4 n) = TextII.qmod 3 n := by
  Hint "条件を満たす写像の存在を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "写像 F と値についての条件を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨F, hF⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨F, hF⟩
  Hint "法3で0と4が等しいことを示せば矛盾します。"
  Hint (hidden := true) "入力例：`apply TextII.q3ZeroNeFour`。変数名は画面に合わせてください。"
  apply TextII.q3ZeroNeFour
  Hint (strict := true) "法4の等号の両辺に F を適用します。"
  Hint (hidden := true) "入力例：`have heq := congrArg F TextII.q4ZeroEqFour`。変数名は画面に合わせてください。"
  have heq := congrArg F TextII.q4ZeroEqFour
  Hint "指定された対応に従って出力を書き換えます。"
  Hint (hidden := true) "入力例：`rw [hF 0, hF 4] at heq`。変数名は画面に合わせてください。"
  rw [hF 0, hF 4] at heq
  Hint "得られた等号を利用します。"
  Hint (hidden := true) "入力例：`exact heq`。変数名は画面に合わせてください。"
  exact heq

NewTheorem TextII.q3ZeroNeFour

Conclusion "式が well-defined でないことを存在の否定として証明しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 条件を満たす写像の存在を仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 写像 F と値についての条件を取り出します。 Lean：`rcases h with ⟨F, hF⟩`\n3. 結論を導く定理の前提を新たな目標とする。 法3で0と4が等しいことを示せば矛盾します。 Lean：`apply TextII.q3ZeroNeFour`\n4. 後で利用する中間結果を証明する。 法4の等号の両辺に F を適用します。 Lean：`have heq := congrArg F TextII.q4ZeroEqFour`\n5. 等式または同値を用いて書き換える。 指定された対応に従って出力を書き換えます。 Lean：`rw [hF 0, hF 4] at heq`\n6. 得られた証明を現在の結論に適用する。 得られた等号を利用します。 Lean：`exact heq`"
