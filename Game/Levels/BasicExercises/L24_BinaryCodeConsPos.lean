import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 24
Title "空でない列の符号は正"

Introduction "
有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

空列だけが符号0になる理由を確認します。
"

/-- 空でない列の符号は正。 -/
Statement (b : Bool) (l : List Bool) : 0 < TextII.binaryCode (b :: l) := by
  Hint (strict := true) "先頭のビットで場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`cases {b}`"
  cases b
  Hint (strict := true) "falseの再帰規則を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 0 < 2 * TextII.binaryCode {l} + 1`"
  change 0 < 2 * TextII.binaryCode l + 1
  Hint (strict := true) "自然数の符号に1を足すので正です。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "trueの再帰規則を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 0 < 2 * TextII.binaryCode {l} + 2`"
  change 0 < 2 * TextII.binaryCode l + 2
  Hint (strict := true) "自然数の符号に2を足すので正です。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.binaryCodeExample

Conclusion "
### 証明を振り返る
先頭があれば残りの符号を 2 倍してから 1 または 2 を足します。結果は必ず正なので、空列の符号 0 と混同しません。
"
