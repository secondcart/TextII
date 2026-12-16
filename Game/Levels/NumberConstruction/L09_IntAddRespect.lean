import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 9
Title "整数加法は代表元によらない"

Introduction "
一つの整数を表す組は何通りもあります。組を取り替えても同じ結果になることを交差和で確かめてから、商型の等号に移ります。

式を整理して `p.1 + q.1 + (p'.2 + q'.2) = p.2 + q.2 + (p'.1 + q'.1)` という形で考えてみましょう。
"

/-- 整数加法は代表元によらない。 -/
Statement (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intAddPair p q) (TextII.intAddPair p' q') := by
  Hint (strict := true) "第一の代表元の等式です。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRel_iff] at {hp}`"
  rw [TextII.intRel_iff] at hp
  Hint (strict := true) "第二の代表元の等式です。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.intRel_iff] at {hq}`"
  rw [TextII.intRel_iff] at hq
  Hint (strict := true) "出力の同値関係を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.intRel_iff, TextII.intAddPair]`"
  simp only [TextII.intRel_iff, TextII.intAddPair]
  Hint (strict := true) "二つの等式を足して整理します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewDefinition TextII.intAddPair
NewTheorem TextII.intExampleTwo

Conclusion "
### 証明を振り返る
足す二組をそれぞれ同値な組に替えても、二つの交差和の等式を足せば結果の同値性が得られます。したがって和は代表元の選び方に依存しません。
"
