import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 6
Title "可算かつ無限なら可算無限"

Introduction "可算かつ無限なら可算無限。各段階で仮定とゴールの対応を確認しましょう。"

/-- 可算かつ無限なら可算無限。 -/
Statement (α : Type*) [Countable α] [Infinite α] : TextII.CountablyInfinite α := by
  Hint "αから自然数への単射を得ます。"
  rcases Countable.exists_injective_nat α with ⟨f, hf⟩
  Hint "第18回で証明した定理を二方向の単射に適用します。"
  rcases TextII.schroederBernstein (Infinite.natEmbedding α) f (Infinite.natEmbedding α).injective hf with ⟨g, hg⟩
  Hint "全単射をEquivにまとめます。"
  exact ⟨Equiv.ofBijective g hg⟩

NewDefinition Infinite.natEmbedding

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
