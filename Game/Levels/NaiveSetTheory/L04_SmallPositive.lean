import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 4
Title "具体例：2は限定した集合に属する"

Introduction "−3 以上 3 以下の整数から非負の元だけを取り出します。2 は元の集合に属し、さらに非負です。"

/-- 具体例：2は限定した集合に属する。 -/
Statement : (2 : ℤ) ∈ TextII.nonnegativeSmallInts := by
  Hint "三つの不等式に展開します。"
  Hint (hidden := true) "入力例：`change (-3 ≤ (2 : ℤ) ∧ 2 ≤ 3) ∧ 0 ≤ 2`。変数名は画面に合わせてください。"
  change (-3 ≤ (2 : ℤ) ∧ 2 ≤ 3) ∧ 0 ≤ 2
  Hint "具体的な数の大小関係を計算します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewDefinition TextII.smallInts TextII.nonnegativeSmallInts

Conclusion "具体例：2は限定した集合に属するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 三つの不等式に展開します。 Lean：`change (-3 ≤ (2 : ℤ) ∧ 2 ≤ 3) ∧ 0 ≤ 2`\n2. 具体的な数値を計算する。 具体的な数の大小関係を計算します。 Lean：`norm_num`"
