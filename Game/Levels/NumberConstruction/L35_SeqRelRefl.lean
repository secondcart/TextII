import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 35
Title "Cauchy列の関係：反射性"

Introduction "Cauchy列の関係：反射性。定義と既習の定理を一つずつ使いましょう。"

/-- Cauchy列の関係：反射性。 -/
Statement (q : TextII.CauchySeq) : TextII.seqRel q q := by
  Hint "正の誤差を取ります。"
  Hint (hidden := true) "入力例：`intro ε hε`。変数名は画面に合わせてください。"
  intro ε hε
  Hint "添字0を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨0, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨0, ?_⟩
  Hint "任意の添字を取ります。"
  Hint (hidden := true) "入力例：`intro n hn`。変数名は画面に合わせてください。"
  intro n hn
  Hint "同じ数の差と0の絶対値を簡約します。"
  Hint (hidden := true) "入力例：`simp only [sub_self, abs_zero]`。変数名は画面に合わせてください。"
  simp only [sub_self, abs_zero]
  Hint "正の誤差という仮定を使います。"
  Hint (hidden := true) "入力例：`exact hε`。変数名は画面に合わせてください。"
  exact hε

NewDefinition TextII.CauchySeq TextII.seqRel
NewTheorem TextII.constCauchy

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 正の誤差を取ります。 Lean：`intro ε hε`\n2. 現在のゴールに対応する証明操作を行う。 添字0を選びます。 Lean：`refine ⟨0, ?_⟩`\n3. 仮定を置くか、任意の対象を固定する。 任意の添字を取ります。 Lean：`intro n hn`\n4. 指定された規則で式を簡約する。 同じ数の差と0の絶対値を簡約します。 Lean：`simp only [sub_self, abs_zero]`\n5. 得られた証明を現在の結論に適用する。 正の誤差という仮定を使います。 Lean：`exact hε`"
