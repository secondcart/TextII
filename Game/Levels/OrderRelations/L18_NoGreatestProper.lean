import Game.Topics.OrderRelations

World "OrderRelations"
Level 18
Title "例12.3：真部分集合全体に最大元はない"

Introduction "X に異なる二元がある場合、真部分集合全体に最大元は存在しません。教科書の X3 に適用できます。"

/-- 例12.3：真部分集合全体に最大元はない。表示された命題を証明してください。 -/
Statement {α : Type*} (X : Set α) (a b : α) (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) : ¬ ∃ m, TextII.GreatestIn (fun S T : Set α => S ⊆ T) (TextII.properSets X) m := by
  Hint "最大元があると仮定します。"
  intro h
  Hint "最大元 m とその性質を取り出します。"
  rcases h with ⟨m, hm⟩
  Hint "二つの真部分集合の共通上界が存在しない定理を使います。"
  apply TextII.noUpperOmissions X a b hne
  Hint "最大元 m を上界候補にします。"
  refine ⟨m, hm.1, ?_, ?_⟩
  Hint "a を除いた集合は最大元に含まれます。"
  exact hm.2 _ (TextII.omitProper X a ha)
  Hint "b を除いた集合も最大元に含まれます。"
  exact hm.2 _ (TextII.omitProper X b hb)

NewTheorem TextII.noUpperOmissions

Conclusion "極大元が存在しても最大元が存在するとは限りません。"
