import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 26
Title "例16.5：指定された法4から法3への写像は存在しない"

Introduction "法4から法3への写像すべてが存在しないのではなく、同じ整数の代表元を対応させる指定の式が不可能です。"

/-- 例16.5：指定された法4から法3への写像は存在しない。 -/
Statement : ¬ ∃ F : TextII.Mod 4 → TextII.Mod 3, ∀ n : ℤ, F (TextII.qmod 4 n) = TextII.qmod 3 n := by
  Hint "条件を満たす写像の存在を仮定します。"
  intro h
  Hint "写像 F と値についての条件を取り出します。"
  rcases h with ⟨F, hF⟩
  Hint "法3で0と4が等しいことを示せば矛盾します。"
  apply TextII.q3ZeroNeFour
  Hint "法4の等号の両辺に F を適用します。"
  have heq := congrArg F TextII.q4ZeroEqFour
  Hint "指定された対応に従って出力を書き換えます。"
  rw [hF 0, hF 4] at heq
  Hint "得られた等号を利用します。"
  exact heq

NewTheorem TextII.q3ZeroNeFour

Conclusion "式が well-defined でないことを存在の否定として証明しました。"
