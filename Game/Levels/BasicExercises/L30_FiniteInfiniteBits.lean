import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 30
Title "有限列全体と無限列全体の違い"

Introduction "
有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

長さに上限がない有限列全体と、一つの列自体が無限に続く無限列全体は異なります。
"

/-- 有限列全体と無限列全体の違い。 -/
Statement : Countable (List Bool) ∧ ¬ Countable TextII.BitSeq := by
  Hint (strict := true) "有限列と無限列の二つの主張に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "有限列の符号化を利用した定理です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.binaryListsCountable`"
  exact TextII.binaryListsCountable
  Hint (strict := true) "第20ワールドの対角線論法の結果です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.bitSeqNotCountable`"
  exact TextII.bitSeqNotCountable

NewTheorem TextII.binaryListsCountable

Conclusion "
### 証明を振り返る
有限列は長さに上限がなくても、一列ごとに一つの自然数で符号化できます。無限列全体ではどんな列挙にも対角線で漏れが作れるため、非可算になります。
"
