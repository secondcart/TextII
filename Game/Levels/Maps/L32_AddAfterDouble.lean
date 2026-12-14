import Game.Topics.Maps

World "Maps"
Level 32
Title "演習13.6-A：二倍してから足す"

Introduction "f(x)=2x、g(x)=x+1 とします。まず f、次に g を適用します。"

/-- 演習13.6-A：二倍してから足す。表示された命題を証明してください。 -/
Statement : TextII.addOne ∘ TextII.doubleMap = (fun x : ℝ => 2 * x + 1) := by
  Hint "任意の入力で比較します。"
  funext x
  Hint "定義を展開すると同じ式です。"
  rfl

NewTheorem TextII.restrictedNoCollision
NewDefinition TextII.doubleMap

Conclusion "g ∘ f の式は 2x+1 です。"
