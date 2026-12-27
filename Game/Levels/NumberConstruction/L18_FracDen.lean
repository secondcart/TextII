import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 18
Title "分母の非零条件"

Introduction "
整数を作るときは自然数の組をすべて使いました。分数を表す整数の組では、第二成分にどんな条件が要りますか。

`TextII.RatPair` の分母 `p.2` は値 `p.2.val` と条件の証明を一緒に持ちます。画面では分母の値が `↑p.2` と表示されることがあります。
"

/-- 分母の非零条件。 -/
Statement (p : TextII.RatPair) : p.2.val ≠ 0 := by
  Hint "部分型の値を取り出すのは `.val` です。条件の証明を取り出すほうの名前を思い出しましょう。"
  Hint (hidden := true) "入力例　`exact {p}.2.property`"
  exact p.2.property

NewDefinition TextII.RatPair
NewTheorem TextII.intNegMk

Conclusion "
### 証明を振り返る
分母が 0 でないことは組を作るときに確認してあります。`p.2.property` がその証明です。第21問で、この条件がどこに必要かを確かめます。
"
