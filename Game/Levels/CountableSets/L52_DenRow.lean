import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 52
Title "任意演習19.9-A：分母固定の集合は可算"

Introduction "任意演習19.9-A：分母固定の集合は可算。各段階で仮定とゴールの対応を確認しましょう。"

/-- 任意演習19.9-A：分母固定の集合は可算。 -/
Statement (q : TextII.PosNat) : (TextII.denominatorRow q).Countable := by
  Hint "分母固定の集合を写像の像に展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.denominatorRow`。変数名は画面に合わせてください。"
  unfold TextII.denominatorRow
  Hint "整数の可算性と像の定理を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.countableRange (fun p : ℤ => (p : ℚ) / (q.val : ℚ))`。変数名は画面に合わせてください。"
  exact TextII.countableRange (fun p : ℤ => (p : ℚ) / (q.val : ℚ))

NewDefinition TextII.denominatorRow
NewTheorem TextII.exercise19_8

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 分母固定の集合を写像の像に展開します。 Lean：`unfold TextII.denominatorRow`\n2. 得られた証明を現在の結論に適用する。 整数の可算性と像の定理を利用します。 Lean：`exact TextII.countableRange (fun p : ℤ => (p : ℚ) / (q.val : ℚ))`"
