import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 9
Title "整数の番号は非負"

Introduction "整数の番号は非負。各段階で仮定とゴールの対応を確認しましょう。"

/-- 整数の番号は非負。 -/
Statement (z : ℤ) : 0 ≤ TextII.intRankZ z := by
  Hint (strict := true) "正か非正かで分けます。"
  Hint (hidden := true) "入力例：`by_cases hz : 0 < z`。変数名は画面に合わせてください。"
  by_cases hz : 0 < z
  Hint "番号付けの定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.intRankZ`。変数名は画面に合わせてください。"
  unfold TextII.intRankZ
  Hint "正の場合は2z-1です。"
  Hint (hidden := true) "入力例：`rw [if_pos hz]`。変数名は画面に合わせてください。"
  rw [if_pos hz]
  Hint "正の整数は1以上です。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "非正の場合も定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.intRankZ`。変数名は画面に合わせてください。"
  unfold TextII.intRankZ
  Hint "非正の場合は-2zです。"
  Hint (hidden := true) "入力例：`rw [if_neg hz]`。変数名は画面に合わせてください。"
  rw [if_neg hz]
  Hint "非正の整数の符号を変えると非負です。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewDefinition TextII.intRankZ
NewTheorem TextII.countableIffFiniteOrCountablyInfinite

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 命題の真偽で場合分けする。 正か非正かで分けます。 Lean：`by_cases hz : 0 < z`\n2. 定義を展開する。 番号付けの定義を展開します。 Lean：`unfold TextII.intRankZ`\n3. 等式または同値を用いて書き換える。 正の場合は2z-1です。 Lean：`rw [if_pos hz]`\n4. 整数・自然数の線形算術を確認する。 正の整数は1以上です。 Lean：`omega`\n5. 定義を展開する。 非正の場合も定義を展開します。 Lean：`unfold TextII.intRankZ`\n6. 等式または同値を用いて書き換える。 非正の場合は-2zです。 Lean：`rw [if_neg hz]`\n7. 整数・自然数の線形算術を確認する。 非正の整数の符号を変えると非負です。 Lean：`omega`"
