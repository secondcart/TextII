import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 25
Title "具体例：包含と非所属を同時に証明する"

Introduction "
空集合と、空集合だけを含む集合を二つの記号で表します。両方について E の真偽を書き出し、自己所属するものがあるかを調べてください。

一般定理に具体的な関係と対象を代入します。
"

/-- 具体例：包含と非所属を同時に証明する。 -/
Statement : TextII.ObjectSubset TextII.toyMem true true ∧ ¬ TextII.toyMem true true := by
  Hint (strict := true) "一般定理に具体的な関係と対象を代入します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.boundedRussellBoth TextII.toyMem true true TextII.toyBounded`"
  exact TextII.boundedRussellBoth TextII.toyMem true true TextII.toyBounded

NewTheorem TextII.boundedRussellBoth TextII.toyBounded

Conclusion "
### 証明を振り返る
A が自分自身の部分集合であることと、A が自分自身の元でないことは両立します。前者は各元についての条件、後者は A 自体についての条件です。
"
