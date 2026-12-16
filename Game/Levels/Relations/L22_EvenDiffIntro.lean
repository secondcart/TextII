import Game.Topics.Relations

World "Relations"
Level 22
Title "差が偶数となる関係：成立"

Introduction "evenDiff a b は a-b = 2*k となる整数 k が存在することです。1 と 3 はどちらも奇数です。"

/-- 差が偶数となる関係：成立。表示された命題を証明してください。 -/
Statement : TextII.evenDiff 1 3 := by
  Hint "関係の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.evenDiff`。変数名は画面に合わせてください。"
  unfold TextII.evenDiff
  Hint "1-3 = -2 なので証人として -1 を与えます。"
  Hint (hidden := true) "入力例：`refine ⟨-1, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨-1, ?_⟩
  Hint "数値計算で等式を証明します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewDefinition TextII.evenDiff
NewTheorem TextII.dvdRelNotAntisymm

Conclusion "差が偶数になることを具体的な証人で確認しました。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 関係の定義を展開します。 Lean：`unfold TextII.evenDiff`\n2. 現在のゴールに対応する証明操作を行う。 1-3 = -2 なので証人として -1 を与えます。 Lean：`refine ⟨-1, ?_⟩`\n3. 具体的な数値を計算する。 数値計算で等式を証明します。 Lean：`norm_num`"
