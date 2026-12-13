import Game.Topics.OrderRelations

World "OrderRelations"
Level 13
Title "一点を除いた真部分集合は極大"

Introduction "真部分集合をさらに大きくすると、除いた元を加えることになり X 自身になってしまいます。"

/-- 一点を除いた真部分集合は極大。表示された命題を証明してください。 -/
Statement {α : Type*} (X : Set α) (a : α) (ha : a ∈ X) : TextII.MaximalIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) (X \ {a}) := by
  Hint "任意の元と a の等号で場合分けします。"
  classical
  Hint "先ほどの真部分集合性を再利用します。"
  refine ⟨TextII.omitProper X a ha, ?_⟩
  Hint "真に大きい真部分集合 T があると仮定します。"
  intro h
  Hint "T と真部分集合性・包含・非等号を取り出します。"
  rcases h with ⟨T, hT, hsub, hne⟩
  Hint "T が X の真部分集合である条件を展開します。"
  change T ⊆ X ∧ T ≠ X at hT
  Hint "差集合と T の等号を示せば矛盾します。"
  apply hne
  Hint "逆向きの包含を示します。"
  apply Set.Subset.antisymm hsub
  Hint "T の任意の元を取ります。"
  intro x hx
  Hint "差集合の所属条件を展開します。"
  change x ∈ X ∧ x ∉ ({a} : Set α)
  Hint "T は X の部分集合なので第一条件が成立します。"
  refine ⟨hT.1 hx, ?_⟩
  Hint "x が a の一点集合に属すると仮定します。"
  intro hxa
  Hint "一点集合への所属を等号にします。"
  have heq : x = a := Set.mem_singleton_iff.mp hxa
  Hint "x を a に置き換えます。"
  subst x
  Hint "T = X を示せば矛盾です。"
  apply hT.2
  Hint "X が T に含まれることを示します。"
  apply Set.Subset.antisymm hT.1
  Hint "X の任意の元を取ります。"
  intro y hy
  Hint "除いた元 a かどうかで場合分けします。"
  by_cases hyEq : y = a
  Hint "y が a の場合に置き換えます。"
  subst y
  Hint "a は T に属するという仮定があります。"
  exact hx
  Hint "a でなければ差集合から T への包含を使います。"
  apply hsub
  Hint "X への所属と一点集合への非所属を組み合わせます。"
  exact ⟨hy, fun h => hyEq (Set.mem_singleton_iff.mp h)⟩

NewTheorem TextII.omitProper

Conclusion "具体例の三つの極大元を一つの一般定理から得られます。"
