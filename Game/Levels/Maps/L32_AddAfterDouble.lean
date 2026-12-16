import Game.Topics.Maps

World "Maps"
Level 32
Title "二倍してから足す"

Introduction "
倍にする操作と 1 を足す操作を比べます。結合する順序と、関数を適用する順序は区別しましょう。

f(x)=2x、g(x)=x+1 とします。まず f、次に g を適用します。
"

/-- 二倍してから足す。 -/
Statement : TextII.addOne ∘ TextII.doubleMap = (fun x : ℝ => 2 * x + 1) := by
  Hint (strict := true) "任意の入力で比較します。"
  Hint (hidden := true) (strict := true) "入力例　`funext x`"
  funext x
  Hint (strict := true) "定義を展開すると同じ式です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.restrictedNoCollision
NewDefinition TextII.doubleMap

Conclusion "
### 紙の証明
入力 x をまず 2 倍すると 2x です。その出力に 1 を足すと 2x+1 です。任意の x で同じ出力が得られるので、関数の外延性から二つの関数は一致します。
"
