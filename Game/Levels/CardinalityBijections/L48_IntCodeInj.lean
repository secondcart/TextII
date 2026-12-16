import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 48
Title "演習18.5-B：整数の符号化は単射"

Introduction "同符号なら線形等式から入力の一致を導き、異符号なら奇数と偶数の一致から矛盾を導きます。"

/-- 演習18.5-B：整数の符号化は単射。 -/
Statement : Function.Injective TextII.intCode := by
  Hint "符号化した二つの値の等号を仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint (strict := true) "a が非負かどうかで場合分けします。"
  Hint (hidden := true) "入力例：`by_cases ha : 0 ≤ a`。変数名は画面に合わせてください。"
  by_cases ha : 0 ≤ a
  Hint (strict := true) "a が非負の場合に b の符号を分けます。"
  Hint (hidden := true) "入力例：`by_cases hb : 0 ≤ b`。変数名は画面に合わせてください。"
  by_cases hb : 0 ≤ b
  Hint "両方とも非負の場合の式にします。"
  Hint (hidden := true) "入力例：`simp only [TextII.intCode, if_pos ha, if_pos hb] at hab`。変数名は画面に合わせてください。"
  simp only [TextII.intCode, if_pos ha, if_pos hb] at hab
  Hint "2a+1=2b+1 から a=b を導きます。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "a が非負、b が負の場合の式にします。"
  Hint (hidden := true) "入力例：`simp only [TextII.intCode, if_pos ha, if_neg hb] at hab`。変数名は画面に合わせてください。"
  simp only [TextII.intCode, if_pos ha, if_neg hb] at hab
  Hint "奇数と偶数の等号は矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint (strict := true) "a が負の場合に b の符号を分けます。"
  Hint (hidden := true) "入力例：`by_cases hb : 0 ≤ b`。変数名は画面に合わせてください。"
  by_cases hb : 0 ≤ b
  Hint "a が負、b が非負の場合の式にします。"
  Hint (hidden := true) "入力例：`simp only [TextII.intCode, if_neg ha, if_pos hb] at hab`。変数名は画面に合わせてください。"
  simp only [TextII.intCode, if_neg ha, if_pos hb] at hab
  Hint "偶数と奇数の等号は矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "両方とも負の場合の式にします。"
  Hint (hidden := true) "入力例：`simp only [TextII.intCode, if_neg ha, if_neg hb] at hab`。変数名は画面に合わせてください。"
  simp only [TextII.intCode, if_neg ha, if_neg hb] at hab
  Hint "-2a=-2b から a=b を導きます。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.intCodePos

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 符号化した二つの値の等号を仮定します。 Lean：`intro a b hab`\n2. 命題の真偽で場合分けする。 a が非負かどうかで場合分けします。 Lean：`by_cases ha : 0 ≤ a`\n3. 命題の真偽で場合分けする。 a が非負の場合に b の符号を分けます。 Lean：`by_cases hb : 0 ≤ b`\n4. 指定された規則で式を簡約する。 両方とも非負の場合の式にします。 Lean：`simp only [TextII.intCode, if_pos ha, if_pos hb] at hab`\n5. 整数・自然数の線形算術を確認する。 2a+1=2b+1 から a=b を導きます。 Lean：`omega`\n6. 指定された規則で式を簡約する。 a が非負、b が負の場合の式にします。 Lean：`simp only [TextII.intCode, if_pos ha, if_neg hb] at hab`\n7. 整数・自然数の線形算術を確認する。 奇数と偶数の等号は矛盾します。 Lean：`omega`\n8. 命題の真偽で場合分けする。 a が負の場合に b の符号を分けます。 Lean：`by_cases hb : 0 ≤ b`\n9. 指定された規則で式を簡約する。 a が負、b が非負の場合の式にします。 Lean：`simp only [TextII.intCode, if_neg ha, if_pos hb] at hab`\n10. 整数・自然数の線形算術を確認する。 偶数と奇数の等号は矛盾します。 Lean：`omega`\n11. 指定された規則で式を簡約する。 両方とも負の場合の式にします。 Lean：`simp only [TextII.intCode, if_neg ha, if_neg hb] at hab`\n12. 整数・自然数の線形算術を確認する。 -2a=-2b から a=b を導きます。 Lean：`omega`"
