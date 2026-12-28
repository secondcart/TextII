import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 24
Title "空でない列の符号は正"

Introduction "
空列に割り当てた 0 を、先頭のある列にも割り当ててしまうことはあるでしょうか。先頭を付けるときに足す数に注目しましょう。
"

/-- 空でない列の符号は正。 -/
Statement (b : Bool) (l : List Bool) : 0 < TextII.binaryCode (b :: l) := by
  Hint "先頭のビットで計算規則を選びます。"
  Hint (hidden := true) "入力例　`cases {b}`"
  cases b
  Hint "`false` を付ける規則で符号を書き出します。"
  Hint (hidden := true) "入力例　`change 0 < 2 * TextII.binaryCode {l} + 1`"
  change 0 < 2 * TextII.binaryCode l + 1
  Hint "残りの符号が 0 でも、加える数は正です。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "`true` を付ける規則に切り替えます。"
  Hint (hidden := true) "入力例　`change 0 < 2 * TextII.binaryCode {l} + 2`"
  change 0 < 2 * TextII.binaryCode l + 2
  Hint "今度も残りの符号が自然数であることから正値性が従います。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.binaryCodeExample

Conclusion "
### 証明を振り返る
残りの符号を `k` とすると、新しい符号は `2k + 1` または `2k + 2` です。`k ≥ 0` なのでいずれも正です。これで空列と先頭のある列を符号で区別できます。
"
