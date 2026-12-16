import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 25
Title "同じ符号なら先頭と残りの符号が一致"

Introduction "
有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

先頭が違う場合を排除し、先頭が同じ場合は残りの列の符号に帰着します。
"

/-- 同じ符号なら先頭と残りの符号が一致。 -/
Statement (b c : Bool) (l r : List Bool) (h : TextII.binaryCode (b :: l) = TextII.binaryCode (c :: r)) : b = c ∧ TextII.binaryCode l = TextII.binaryCode r := by
  Hint (strict := true) "先頭の四通りを調べます。"
  Hint (hidden := true) (strict := true) "入力例　`cases {b} <;> cases {c}`"
  cases b <;> cases c
  Hint (strict := true) "両方falseの再帰規則を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.binaryCode] at {h}`"
  simp [TextII.binaryCode] at h
  Hint (strict := true) "先頭の等号と残りの符号の等号です。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨rfl, by omega⟩`"
  exact ⟨rfl, by omega⟩
  Hint (strict := true) "falseとtrueの再帰規則を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.binaryCode] at {h}`"
  simp [TextII.binaryCode] at h
  Hint (strict := true) "奇数と偶数なので矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "trueとfalseの再帰規則を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.binaryCode] at {h}`"
  simp [TextII.binaryCode] at h
  Hint (strict := true) "偶数と奇数なので矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "両方trueの再帰規則を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [TextII.binaryCode] at {h}`"
  simp [TextII.binaryCode] at h
  Hint (strict := true) "先頭の等号と残りの符号の等号です。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨rfl, by omega⟩`"
  exact ⟨rfl, by omega⟩

NewTheorem TextII.binaryCodeConsPos

Conclusion "
### 証明を振り返る
符号の奇偶から先頭の値を判別できます。同じ加数を取り除き 2 で割れば残りの符号も一致し、復元を一段進められます。
"
