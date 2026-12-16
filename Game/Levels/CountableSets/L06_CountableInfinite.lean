import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 6
Title "可算かつ無限なら可算無限"

Introduction "可算かつ無限なら可算無限。各段階で仮定とゴールの対応を確認しましょう。"

/-- 可算かつ無限なら可算無限。 -/
Statement (α : Type*) [Countable α] [Infinite α] : TextII.CountablyInfinite α := by
  Hint "αから自然数への単射を得ます。"
  Hint (hidden := true) "入力例：`rcases Countable.exists_injective_nat α with ⟨f, hf⟩`。変数名は画面に合わせてください。"
  rcases Countable.exists_injective_nat α with ⟨f, hf⟩
  Hint "第18回で証明した定理を二方向の単射に適用します。"
  Hint (hidden := true) "入力例：`rcases TextII.schroederBernstein (Infinite.natEmbedding α) f (Infinite.natEmbedding α).injective hf with ⟨g, hg⟩`。変数名は画面に合わせてください。"
  rcases TextII.schroederBernstein (Infinite.natEmbedding α) f (Infinite.natEmbedding α).injective hf with ⟨g, hg⟩
  Hint "全単射をEquivにまとめます。"
  Hint (hidden := true) "入力例：`exact ⟨Equiv.ofBijective g hg⟩`。変数名は画面に合わせてください。"
  exact ⟨Equiv.ofBijective g hg⟩

NewDefinition Infinite.natEmbedding

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 αから自然数への単射を得ます。 Lean：`rcases Countable.exists_injective_nat α with ⟨f, hf⟩`\n2. 仮定を分解し、必要な証人や条件を取り出す。 第18回で証明した定理を二方向の単射に適用します。 Lean：`rcases TextII.schroederBernstein (Infinite.natEmbedding α) f (Infinite.natEmbedding α).injective hf with ⟨g, hg⟩`\n3. 得られた証明を現在の結論に適用する。 全単射をEquivにまとめます。 Lean：`exact ⟨Equiv.ofBijective g hg⟩`"
