import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 48
Title "有理数の切断：さらに大きい元"

Introduction "
第47問では小さいほうへ動きました。今度は x より大きく、しかもまだ境界 r に届かない有理数を作れますか。
"

/-- 有理数の切断：さらに大きい元。 -/
Statement (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∃ y ∈ TextII.rationalCut r, x < y := by
  Hint "集合内の元と所属の証明を受け取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "所属の仮定を端点との大小関係に直します。"
  Hint (hidden := true) "入力例　`change {x} < {r} at {hx}`"
  change x < r at hx
  Hint "第19回第46問で考えたように、異なる二つの有理数の間から一つ選びます。"
  Hint (hidden := true) "入力例　`refine ⟨({x} + {r}) / 2, ?_, ?_⟩`"
  refine ⟨(x + r) / 2, ?_, ?_⟩
  Hint "選んだ候補の所属を、端点との厳密な不等式に直します。"
  Hint (hidden := true) "入力例　`change ({x} + {r}) / 2 < {r}`"
  change (x + r) / 2 < r
  Hint "候補が上の端点を下回ることを、もとの不等式から示します。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith
  Hint "今度は同じ仮定から、候補が出発点を上回ることを示します。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.rationalCutDownward

Conclusion "
### 証明を振り返る
例えば x と r の中点は有理数で、x < (x + r)/2 < r です。どの元からも集合の中でより大きな元に進めるので、最大元はありません。
"
