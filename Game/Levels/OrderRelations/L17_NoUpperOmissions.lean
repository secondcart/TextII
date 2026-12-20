import Game.Topics.OrderRelations

World "OrderRelations"
Level 17
Title "二つの集合をともに含む真部分集合はない"

Introduction "
第15問の二つの集合を両方とも含む真部分集合があるか、一般の X で考えます。`a ≠ b` のもとで、X の任意の元 x がどちらか一方に入ることを示しましょう。

`x = a` かどうかを `by_cases` で分けるときに排中律を使います。等しい場合は `subst x` で、仮定の中の x も a に置き換えられます。
"

/-- 二つの集合をともに含む真部分集合はない。 -/
Statement {α : Type*} (X : Set α) (a b : α) (hne : a ≠ b) : ¬ ∃ T ∈ TextII.properSets X, X \ {a} ⊆ T ∧ X \ {b} ⊆ T := by
  Hint "真部分集合の中に共通の上界 T があると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "上界候補と二つの包含を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨T, hT, haT, hbT⟩`"
  rcases h with ⟨T, hT, haT, hbT⟩
  Hint (strict := true) "{T} = {X} を示せば矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hT}.2`"
  apply hT.2
  Hint "{X} が {T} に含まれることを示します。"
  Hint (hidden := true) "入力例　`apply Set.Subset.antisymm {hT}.1`"
  apply Set.Subset.antisymm hT.1
  Hint "{X} の任意の元 x を取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "{x} が {a} かどうかで分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hxa : {x} = {a}`"
  by_cases hxa : x = a
  Hint "等しい場合は {b} を除いた集合を使います。どちらの包含を適用しますか。"
  Hint (hidden := true) "入力例　`apply {hbT}`"
  apply hbT
  Hint (strict := true) "今は {x} が {a} に等しいので、仮定と目標の両方で {x} を置き換えましょう。"
  Hint (hidden := true) (strict := true) "入力例　`subst {x}`"
  subst x
  Hint "置き換えた後の所属を使います。あとは {a} が {b} の一点集合に入らないことが必要です。"
  Hint (hidden := true) "入力例　`refine ⟨{hx}, ?_⟩`"
  refine ⟨hx, ?_⟩
  Hint "{a} が {b} の一点集合に入ると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "その所属を等号に直すと、最初に与えられた二元の違いに反します。"
  Hint (hidden := true) "入力例　`exact {hne} (Set.mem_singleton_iff.mp {h})`"
  exact hne (Set.mem_singleton_iff.mp h)
  Hint "{x} が {a} でないなら {a} を除いた集合を使います。"
  Hint (hidden := true) "入力例　`apply {haT}`"
  apply haT
  Hint "今度は {x} が {X} に入ることを使い、除いた一点集合への非所属を残しましょう。"
  Hint (hidden := true) "入力例　`refine ⟨{hx}, ?_⟩`"
  refine ⟨hx, ?_⟩
  Hint "{x} が {a} の一点集合に入ると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "一点集合への所属から得られる等号は、今の場合の仮定と矛盾します。"
  Hint (hidden := true) "入力例　`exact {hxa} (Set.mem_singleton_iff.mp {h})`"
  exact hxa (Set.mem_singleton_iff.mp h)

Conclusion "
### 証明を振り返る
`x ∈ X` とします。`x = a` なら `a ≠ b` より `x ∈ X \\ {b}` です。`x ≠ a` なら `x ∈ X \\ {a}` です。この二つの場合を分けるのに排中律を使いました。両方の集合を含む T は X のすべての元を含むので、X の真部分集合にはなれません。
"
