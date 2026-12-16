import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 48
Title "依存する直積から和集合への全射"

Introduction "
可算個の列挙を一つの表と見ます。行の番号と行の中の位置の組を一つの自然数で表せることを使います。

終域の元を先に固定します。それに写る入力を具体的にどう選ぶかがポイントです。
"

/-- 依存する直積から和集合への全射。 -/
Statement {α : Type*} (A : ℕ → Set α) : Function.Surjective (TextII.unionMap A) := by
  Hint (strict := true) "和集合の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "xが所属する集合の添字を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Set.mem_iUnion.mp {x}.property with ⟨n, hn⟩`"
  rcases Set.mem_iUnion.mp x.property with ⟨n, hn⟩
  Hint (strict := true) "添字とその集合の元を証人として選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨⟨{n}, ⟨{x}.val, {hn}⟩⟩, ?_⟩`"
  refine ⟨⟨n, ⟨x.val, hn⟩⟩, ?_⟩
  Hint (strict := true) "和集合の部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "値は同じxです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.unionMap
NewTheorem TextII.countableUnion

Conclusion "
### 証明を振り返る
和集合の元には所属先の添字が少なくとも一つあります。その添字と元を組にしてから添字を忘れれば、指定した元に戻ります。
"
