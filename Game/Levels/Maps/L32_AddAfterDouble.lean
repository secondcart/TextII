import Game.Topics.Maps

World "Maps"
Level 32
Title "二倍してから足す"

Introduction "
ここからは `TextII.doubleMap` で実数を二倍します。第22問のように一つの入力を追い、今度は合成を一つの式で書いた写像と比較しましょう。
"

/-- 二倍してから足す。 -/
Statement : TextII.addOne ∘ TextII.doubleMap = (fun x : ℝ => 2 * x + 1) := by
  Hint "任意の入力で比較します。"
  Hint (hidden := true) "入力例　`funext x`"
  funext x
  Hint "合成を開き、二倍されるのがどの部分かを右辺と比べましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.restrictedNoCollision
NewDefinition TextII.doubleMap

Conclusion "
### 紙の証明
入力 x をまず 2 倍すると 2x です。その出力に 1 を足すと 2x+1 です。任意の x で同じ出力が得られるので、関数の外延性から二つの関数は一致します。
"
