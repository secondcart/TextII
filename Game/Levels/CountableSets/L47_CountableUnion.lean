import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 47
Title "可算個の可算集合の和"

Introduction "
可算個の列挙を一つの表と見ます。行の番号と行の中の位置の組を一つの自然数で表せることを使います。

ここで示すのは `(⋃ i, A i).Countable` です。
"

/-- 可算個の可算集合の和。 -/
Statement {α ι : Type*} [Countable ι] (A : ι → Set α) (hA : ∀ i, (A i).Countable) : (⋃ i, A i).Countable := by
  Hint (strict := true) "各集合の可算性を和集合の定理に渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.countable_iUnion {hA}`"
  exact Set.countable_iUnion hA

NewTheorem Set.countable_iUnion

Conclusion "
### 紙の証明
各集合の元を自然数で区別する番号付けを選び、添字にも番号を付ける。和集合の元には、それを含む最初の行の番号と行内の番号の組を割り当てる。この組で元を区別でき、自然数の組全体も可算である。
"
