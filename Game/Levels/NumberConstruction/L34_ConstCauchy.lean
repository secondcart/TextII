import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 34
Title "定数列はCauchy列"

Introduction "定数列はCauchy列。定義と既習の定理を一つずつ使いましょう。"

/-- 定数列はCauchy列。 -/
Statement (a : ℚ) : TextII.RatCauchy (fun _ => a) := by
  Hint "任意の正の有理数を取ります。"
  Hint (hidden := true) "入力例：`intro ε hε`。変数名は画面に合わせてください。"
  intro ε hε
  Hint "添字0で十分です。"
  Hint (hidden := true) "入力例：`refine ⟨0, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨0, ?_⟩
  Hint "十分先の二項を取ります。"
  Hint (hidden := true) "入力例：`intro m n hm hn`。変数名は画面に合わせてください。"
  intro m n hm hn
  Hint "無名関数を展開します。"
  Hint (hidden := true) "入力例：`change |a - a| < ε`。変数名は画面に合わせてください。"
  change |a - a| < ε
  Hint "同じ数の差と0の絶対値を簡約します。"
  Hint (hidden := true) "入力例：`simp only [sub_self, abs_zero]`。変数名は画面に合わせてください。"
  simp only [sub_self, abs_zero]
  Hint "正の誤差という仮定を使います。"
  Hint (hidden := true) "入力例：`exact hε`。変数名は画面に合わせてください。"
  exact hε

NewDefinition TextII.RatCauchy
NewTheorem TextII.ratMulHalf

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の正の有理数を取ります。 Lean：`intro ε hε`\n2. 現在のゴールに対応する証明操作を行う。 添字0で十分です。 Lean：`refine ⟨0, ?_⟩`\n3. 仮定を置くか、任意の対象を固定する。 十分先の二項を取ります。 Lean：`intro m n hm hn`\n4. 定義上等しい具体的な式に読み替える。 無名関数を展開します。 Lean：`change |a - a| < ε`\n5. 指定された規則で式を簡約する。 同じ数の差と0の絶対値を簡約します。 Lean：`simp only [sub_self, abs_zero]`\n6. 得られた証明を現在の結論に適用する。 正の誤差という仮定を使います。 Lean：`exact hε`"
