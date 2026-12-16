import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 47
Title "演習18.5-B：符号化の値は正"

Introduction "非負整数は2z+1、負整数は-2zに送ります。どちらも正の整数になります。"

/-- 演習18.5-B：符号化の値は正。 -/
Statement (z : ℤ) : 0 < TextII.intCode z := by
  Hint (strict := true) "z の符号で場合分けします。"
  Hint (hidden := true) "入力例：`by_cases hz : 0 ≤ z`。変数名は画面に合わせてください。"
  by_cases hz : 0 ≤ z
  Hint "非負の場合の条件分岐を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.intCode`。変数名は画面に合わせてください。"
  unfold TextII.intCode
  Hint "真の分岐を選びます。"
  Hint (hidden := true) "入力例：`rw [if_pos hz]`。変数名は画面に合わせてください。"
  rw [if_pos hz]
  Hint "2z+1 が正であることを示します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "負の場合の条件分岐を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.intCode`。変数名は画面に合わせてください。"
  unfold TextII.intCode
  Hint "偽の分岐を選びます。"
  Hint (hidden := true) "入力例：`rw [if_neg hz]`。変数名は画面に合わせてください。"
  rw [if_neg hz]
  Hint "負の整数 z に対して -2z は正になります。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.posToIntInj if_pos if_neg
NewDefinition TextII.intCode

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 命題の真偽で場合分けする。 z の符号で場合分けします。 Lean：`by_cases hz : 0 ≤ z`\n2. 定義を展開する。 非負の場合の条件分岐を展開します。 Lean：`unfold TextII.intCode`\n3. 等式または同値を用いて書き換える。 真の分岐を選びます。 Lean：`rw [if_pos hz]`\n4. 整数・自然数の線形算術を確認する。 2z+1 が正であることを示します。 Lean：`omega`\n5. 定義を展開する。 負の場合の条件分岐を展開します。 Lean：`unfold TextII.intCode`\n6. 等式または同値を用いて書き換える。 偽の分岐を選びます。 Lean：`rw [if_neg hz]`\n7. 整数・自然数の線形算術を確認する。 負の整数 z に対して -2z は正になります。 Lean：`omega`"
