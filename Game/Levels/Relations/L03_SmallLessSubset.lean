import Game.Topics.Relations

World "Relations"
Level 3
Title "有限集合上の関係は直積の部分集合"

Introduction "smallSet は自然数 1,2,3 の集合です。smallLess は両成分が smallSet に属し、第一成分が第二成分より小さい順序対の集合です。"

/-- 有限集合上の関係は直積の部分集合。表示された命題を証明してください。 -/
Statement : TextII.smallLess ⊆ Set.prod TextII.smallSet TextII.smallSet := by
  Hint "任意の順序対 p と smallLess への所属 hp を導入します。"
  intro p hp
  Hint "hp を三つの条件に展開します。`change p.1 ∈ TextII.smallSet ∧ p.2 ∈ TextII.smallSet ∧ p.1 < p.2 at hp`。"
  change p.1 ∈ TextII.smallSet ∧ p.2 ∈ TextII.smallSet ∧ p.1 < p.2 at hp
  Hint "直積への所属は二つの所属条件の連言です。"
  change p.1 ∈ TextII.smallSet ∧ p.2 ∈ TextII.smallSet
  Hint "hp の最初の条件と、残りの連言の最初の条件を組み合わせます。"
  exact ⟨hp.1, hp.2.1⟩

NewDefinition TextII.smallSet TextII.smallLess

Conclusion "集合 A 上の関係が A × A の部分集合であることを確認しました。"
