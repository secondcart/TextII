import Game.Topics.Maps

World "Maps"
Level 32
Title "演習13.6-A：二倍してから足す"

Introduction "f(x)=2x、g(x)=x+1 とします。まず f、次に g を適用します。"

/-- 演習13.6-A：二倍してから足す。表示された命題を証明してください。 -/
Statement : TextII.addOne ∘ TextII.doubleMap = (fun x : ℝ => 2 * x + 1) := by
  Hint "任意の入力で比較します。"
  Hint (hidden := true) "入力例：`funext x`。変数名は画面に合わせてください。"
  funext x
  Hint "定義を展開すると同じ式です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewTheorem TextII.restrictedNoCollision
NewDefinition TextII.doubleMap

Conclusion "g ∘ f の式は 2x+1 です。\n\n### 証明の流れとLeanの対応\n1. 任意の入力での値の一致を示す。 任意の入力で比較します。 Lean：`funext x`\n2. 両辺が定義上等しいことを確認する。 定義を展開すると同じ式です。 Lean：`rfl`"
