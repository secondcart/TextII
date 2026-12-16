import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 46
Title "有理数の稠密性"

Introduction "有理数の稠密性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 有理数の稠密性。 -/
Statement (a b : ℚ) (h : a < b) : ∃ c : ℚ, a < c ∧ c < b := by
  Hint "二つの有理数の中点を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨(a + b) / 2, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨(a + b) / 2, ?_, ?_⟩
  Hint "中点がaより大きいことを示します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith
  Hint "中点がbより小さいことを示します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem TextII.rationalsCountablyInfinite

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 二つの有理数の中点を選びます。 Lean：`refine ⟨(a + b) / 2, ?_, ?_⟩`\n2. 線形の等式・不等式から結論を導く。 中点がaより大きいことを示します。 Lean：`linarith`\n3. 線形の等式・不等式から結論を導く。 中点がbより小さいことを示します。 Lean：`linarith`"
