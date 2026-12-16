import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 12
Title "整数の番号付けは単射"

Introduction "整数の番号付けは単射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 整数の番号付けは単射。 -/
Statement : Function.Injective TextII.intRankZ := by
  Hint "二つの番号が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint (strict := true) "aの符号で分けます。"
  Hint (hidden := true) "入力例：`by_cases ha : 0 < a`。変数名は画面に合わせてください。"
  by_cases ha : 0 < a
  Hint (strict := true) "bの符号で分けます。"
  Hint (hidden := true) "入力例：`by_cases hb : 0 < b`。変数名は画面に合わせてください。"
  by_cases hb : 0 < b
  Hint "両方正なら一次式を比較します。"
  Hint (hidden := true) "入力例：`simp only [TextII.intRankZ, if_pos ha, if_pos hb] at hab`。変数名は画面に合わせてください。"
  simp only [TextII.intRankZ, if_pos ha, if_pos hb] at hab
  Hint "整数の一次式の等号から入力の等号を得ます。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "一方が正、他方が非正の場合です。"
  Hint (hidden := true) "入力例：`simp only [TextII.intRankZ, if_pos ha, if_neg hb] at hab`。変数名は画面に合わせてください。"
  simp only [TextII.intRankZ, if_pos ha, if_neg hb] at hab
  Hint "奇数と偶数の一致は不可能です。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint (strict := true) "aが非正の場合についてbの符号を分けます。"
  Hint (hidden := true) "入力例：`by_cases hb : 0 < b`。変数名は画面に合わせてください。"
  by_cases hb : 0 < b
  Hint "偶数と奇数の等号になります。"
  Hint (hidden := true) "入力例：`simp only [TextII.intRankZ, if_neg ha, if_pos hb] at hab`。変数名は画面に合わせてください。"
  simp only [TextII.intRankZ, if_neg ha, if_pos hb] at hab
  Hint "奇偶の矛盾を確認します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "両方非正の場合は-2倍の等号です。"
  Hint (hidden := true) "入力例：`simp only [TextII.intRankZ, if_neg ha, if_neg hb] at hab`。変数名は画面に合わせてください。"
  simp only [TextII.intRankZ, if_neg ha, if_neg hb] at hab
  Hint "入力の等号を得ます。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.intRankCast

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの番号が等しいと仮定します。 Lean：`intro a b hab`\n2. 命題の真偽で場合分けする。 aの符号で分けます。 Lean：`by_cases ha : 0 < a`\n3. 命題の真偽で場合分けする。 bの符号で分けます。 Lean：`by_cases hb : 0 < b`\n4. 指定された規則で式を簡約する。 両方正なら一次式を比較します。 Lean：`simp only [TextII.intRankZ, if_pos ha, if_pos hb] at hab`\n5. 整数・自然数の線形算術を確認する。 整数の一次式の等号から入力の等号を得ます。 Lean：`omega`\n6. 指定された規則で式を簡約する。 一方が正、他方が非正の場合です。 Lean：`simp only [TextII.intRankZ, if_pos ha, if_neg hb] at hab`\n7. 整数・自然数の線形算術を確認する。 奇数と偶数の一致は不可能です。 Lean：`omega`\n8. 命題の真偽で場合分けする。 aが非正の場合についてbの符号を分けます。 Lean：`by_cases hb : 0 < b`\n9. 指定された規則で式を簡約する。 偶数と奇数の等号になります。 Lean：`simp only [TextII.intRankZ, if_neg ha, if_pos hb] at hab`\n10. 整数・自然数の線形算術を確認する。 奇偶の矛盾を確認します。 Lean：`omega`\n11. 指定された規則で式を簡約する。 両方非正の場合は-2倍の等号です。 Lean：`simp only [TextII.intRankZ, if_neg ha, if_neg hb] at hab`\n12. 整数・自然数の線形算術を確認する。 入力の等号を得ます。 Lean：`omega`"
