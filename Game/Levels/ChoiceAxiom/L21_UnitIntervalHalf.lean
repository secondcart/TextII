import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 21
Title "閉区間の中で正の元を半分にする"

Introduction "閉区間の中で正の元を半分にする。仮定と証明目標を確認しましょう。"

/-- 閉区間の中で正の元を半分にする。 -/
Statement (m : TextII.ClosedInterval) (hm : 0 < m.val) : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  Hint (strict := true) "部分型の元が閉区間に属する証明を取り出します。"
  Hint (hidden := true) "入力例：`have hbound : (0 : ℝ) ≤ m.val ∧ m.val ≤ 1 := m.property`。変数名は画面に合わせてください。"
  have hbound : (0 : ℝ) ≤ m.val ∧ m.val ≤ 1 := m.property
  Hint "半分の値について閉区間の条件を示します。"
  Hint (hidden := true) "入力例：`change 0 ≤ m.val / 2 ∧ m.val / 2 ≤ 1`。変数名は画面に合わせてください。"
  change 0 ≤ m.val / 2 ∧ m.val / 2 ≤ 1
  Hint "二つの不等式に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "半分は非負です。"
  Hint (hidden := true) "入力例：`linarith [hm]`。変数名は画面に合わせてください。"
  linarith [hm]
  Hint "半分は1以下です。"
  Hint (hidden := true) "入力例：`linarith [hbound.2]`。変数名は画面に合わせてください。"
  linarith [hbound.2]

NewTheorem TextII.positiveIntervalNoLeast

Conclusion "閉区間の中で正の元を半分にするを証明できました。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 部分型の元が閉区間に属する証明を取り出します。 Lean：`have hbound : (0 : ℝ) ≤ m.val ∧ m.val ≤ 1 := m.property`\n2. 定義上等しい具体的な式に読み替える。 半分の値について閉区間の条件を示します。 Lean：`change 0 ≤ m.val / 2 ∧ m.val / 2 ≤ 1`\n3. 結論を構成する条件を個別に示す。 二つの不等式に分けます。 Lean：`constructor`\n4. 線形の等式・不等式から結論を導く。 半分は非負です。 Lean：`linarith [hm]`\n5. 線形の等式・不等式から結論を導く。 半分は1以下です。 Lean：`linarith [hbound.2]`"
