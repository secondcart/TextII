import Game.Topics.Maps

World "Maps"
Level 33
Title "演習13.6-B：足してから二倍する"

Introduction "今度は g、次に f を作用させます。"

/-- 演習13.6-B：足してから二倍する。表示された命題を証明してください。 -/
Statement : TextII.doubleMap ∘ TextII.addOne = (fun x : ℝ => 2 * x + 2) := by
  Hint "任意の入力を取ります。"
  funext x
  Hint "合成と写像の定義を展開します。"
  change 2 * (x + 1) = 2 * x + 2
  Hint "分配法則による等式を示します。"
  ring

NewTheorem TextII.addAfterDouble

Conclusion "f ∘ g の式は 2x+2 です。"
