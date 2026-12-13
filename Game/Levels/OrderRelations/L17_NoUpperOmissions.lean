import Game.Topics.OrderRelations

World "OrderRelations"
Level 17
Title "台集合を制限すると上界が存在しない"

Introduction "X の真部分集合を台集合とします。異なる二元を除いた二集合をともに含む真部分集合はありません。"

/-- 台集合を制限すると上界が存在しない。表示された命題を証明してください。 -/
Statement {α : Type*} (X : Set α) (a b : α) (hne : a ≠ b) : ¬ ∃ T ∈ TextII.properSets X, X \ {a} ⊆ T ∧ X \ {b} ⊆ T := by
  Hint "任意の二元の等号で場合分けできるようにします。"
  classical
  Hint "真部分集合の中に共通の上界 T があると仮定します。"
  intro h
  Hint "上界候補と二つの包含を取り出します。"
  rcases h with ⟨T, hT, haT, hbT⟩
  Hint "真部分集合性を展開します。"
  change T ⊆ X ∧ T ≠ X at hT
  Hint "T = X を示せば矛盾です。"
  apply hT.2
  Hint "X が T に含まれることを示します。"
  apply Set.Subset.antisymm hT.1
  Hint "X の任意の元 x を取ります。"
  intro x hx
  Hint "x が a かどうかで分けます。"
  by_cases hxa : x = a
  Hint "x を a に置き換えます。"
  subst x
  Hint "a は b を除いた集合に属します。"
  apply hbT
  Hint "a と b は異なります。"
  exact ⟨hx, fun h => hne (Set.mem_singleton_iff.mp h)⟩
  Hint "x が a でないなら a を除いた集合を使います。"
  apply haT
  Hint "差集合への所属を与えます。"
  exact ⟨hx, fun h => hxa (Set.mem_singleton_iff.mp h)⟩


Conclusion "上界や上限は台集合に依存します。"
