import Game.Topics.OrderRelations
open scoped Classical

World "OrderRelations"
Level 17
Title "台集合を制限すると上界が存在しない"

Introduction "
X の真部分集合を台集合とします。異なる二元を除いた二集合をともに含む真部分集合はありません。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 台集合を制限すると上界が存在しない。 -/
Statement {α : Type*} (X : Set α) (a b : α) (hne : a ≠ b) : ¬ ∃ T ∈ TextII.properSets X, X \ {a} ⊆ T ∧ X \ {b} ⊆ T := by
  Hint (strict := true) "真部分集合の中に共通の上界 T があると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "上界候補と二つの包含を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨T, hT, haT, hbT⟩`"
  rcases h with ⟨T, hT, haT, hbT⟩
  Hint (strict := true) "{T} = {X} を示せば矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hT}.2`"
  apply hT.2
  Hint (strict := true) "{X} が {T} に含まれることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.Subset.antisymm {hT}.1`"
  apply Set.Subset.antisymm hT.1
  Hint (strict := true) "{X} の任意の元 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "{x} が {a} かどうかで分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hxa : {x} = {a}`"
  by_cases hxa : x = a
  Hint (strict := true) "{x} が {a} に等しい場合です。目標を {a} についての主張に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hxa}]`"
  rw [hxa]
  Hint (strict := true) "{a} は {b} を除いた集合に属します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hbT}`"
  apply hbT
  Hint (strict := true) "{a} は {X} に入り、{b} と異なるので一点集合 {b} には入りません。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hxa} ▸ {hx}, fun h => {hne} (Set.mem_singleton_iff.mp h)⟩`"
  exact ⟨hxa ▸ hx, fun h => hne (Set.mem_singleton_iff.mp h)⟩
  Hint (strict := true) "{x} が {a} でないなら {a} を除いた集合を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply {haT}`"
  apply haT
  Hint (strict := true) "目標は `{x} ∈ {X} \\ \{{a}}` です。差集合への所属を与えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hx}, fun h => {hxa} (Set.mem_singleton_iff.mp h)⟩`"
  exact ⟨hx, fun h => hxa (Set.mem_singleton_iff.mp h)⟩

Conclusion "
### 証明を振り返る
別々の一点を除いた二集合の和は X です。両方を含む X の部分集合は X 自身に限られ、真部分集合に限ると上界はありません。
"
