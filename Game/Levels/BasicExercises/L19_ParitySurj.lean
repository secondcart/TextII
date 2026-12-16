import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 19
Title "演習28.6-D：全射性"

Introduction "二つの原像の構成を組み合わせます。"

/-- 演習28.6-D：全射性。 -/
Statement : Function.Surjective TextII.parityMap := by
  Hint "終域の任意の正の自然数を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint (strict := true) "偶数かどうかを場合分けします。"
  Hint (hidden := true) "入力例：`by_cases h : y.val % 2 = 0`。変数名は画面に合わせてください。"
  by_cases h : y.val % 2 = 0
  Hint "偶数の原像を構成した補助定理を使います。"
  Hint (hidden := true) "入力例：`exact TextII.parityEvenPreimage y h`。変数名は画面に合わせてください。"
  exact TextII.parityEvenPreimage y h
  Hint "奇数の原像を構成した補助定理を使います。"
  Hint (hidden := true) "入力例：`exact TextII.parityOddPreimage y h`。変数名は画面に合わせてください。"
  exact TextII.parityOddPreimage y h

NewTheorem TextII.parityOddPreimage

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 終域の任意の正の自然数を取ります。 Lean：`intro y`\n2. 命題の真偽で場合分けする。 偶数かどうかを場合分けします。 Lean：`by_cases h : y.val % 2 = 0`\n3. 得られた証明を現在の結論に適用する。 偶数の原像を構成した補助定理を使います。 Lean：`exact TextII.parityEvenPreimage y h`\n4. 得られた証明を現在の結論に適用する。 奇数の原像を構成した補助定理を使います。 Lean：`exact TextII.parityOddPreimage y h`"
