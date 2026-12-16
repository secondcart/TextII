import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 18
Title "奇数の原像を構成する"

Introduction "終域の正の奇数 y について、原像は ((y+1)/2, false) です。"

/-- 奇数の原像を構成する。 -/
Statement (y : TextII.PosNat) (h : y.val % 2 ≠ 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  Hint (strict := true) "終域の値の正値性を取ります。"
  Hint (hidden := true) "入力例：`have hy := y.property`。変数名は画面に合わせてください。"
  have hy := y.property
  Hint (strict := true) "奇数の原像の第一成分が正であることを示します。"
  Hint (hidden := true) "入力例：`have hp : 0 < (y.val + 1) / 2 := by omega`。変数名は画面に合わせてください。"
  have hp : 0 < (y.val + 1) / 2 := by omega
  Hint "奇数の原像を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨(⟨(y.val + 1) / 2, hp⟩, false), ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨(⟨(y.val + 1) / 2, hp⟩, false), ?_⟩
  Hint "部分型の値を比較します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "奇数の場合の式を展開します。"
  Hint (hidden := true) "入力例：`change 2 * ((y.val + 1) / 2) - 1 = y.val`。変数名は画面に合わせてください。"
  change 2 * ((y.val + 1) / 2) - 1 = y.val
  Hint "割り算と余りの関係を使います。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.parityEvenPreimage

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 終域の値の正値性を取ります。 Lean：`have hy := y.property`\n2. 後で利用する中間結果を証明する。 奇数の原像の第一成分が正であることを示します。 Lean：`have hp : 0 < (y.val + 1) / 2 := by omega`\n3. 現在のゴールに対応する証明操作を行う。 奇数の原像を選びます。 Lean：`refine ⟨(⟨(y.val + 1) / 2, hp⟩, false), ?_⟩`\n4. 結論を導く定理の前提を新たな目標とする。 部分型の値を比較します。 Lean：`apply Subtype.ext`\n5. 定義上等しい具体的な式に読み替える。 奇数の場合の式を展開します。 Lean：`change 2 * ((y.val + 1) / 2) - 1 = y.val`\n6. 整数・自然数の線形算術を確認する。 割り算と余りの関係を使います。 Lean：`omega`"
