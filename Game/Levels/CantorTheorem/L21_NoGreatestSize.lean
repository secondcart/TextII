import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 21
Title "同じ宇宙レベルでも濃度に最大はない"

Introduction "
冪集合を取るたびに濃度が増えるとしたら、Lean の宇宙レベルも一段ずつ上がるのでしょうか。

`α : Type cantorU` なら、部分集合を述語で表す `Set α` も `Type cantorU` に属します。ゴールで `α` と `β` の宇宙レベルが同じことに注目してください。
"

/-- 同じ宇宙レベルでも濃度に最大はない。 -/
Statement (α : Type cantorU) : ∃ β : Type cantorU, TextII.SizeLT α β := by
  Hint "第19・20問で繰り返した操作なら、宇宙レベルを保ったまま、より大きい型を一つ作れます。"
  Hint (hidden := true) "入力例　`exact ⟨Set {α}, TextII.cantorStrict {α}⟩`"
  exact ⟨Set α, TextII.cantorStrict α⟩

Conclusion "
### 証明を振り返る
どんな `α` を最大の候補としても、`β = Set α` が同じ宇宙レベルにあり、`α` より真に大きな濃度を持ちます。宇宙レベルが同じでも、元どうしの全単射があるとは限りません。
"
