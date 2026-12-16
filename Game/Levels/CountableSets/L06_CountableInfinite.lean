import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 6
Title "可算かつ無限なら可算無限"

Introduction "
「可算」は自然数へ単射があることです。有限の型もここに含みます。自然数と全単射がある場合だけを「可算無限」と呼びます。

αから自然数への単射を得ます。
"

/-- 可算かつ無限なら可算無限。 -/
Statement (α : Type*) [Countable α] [Infinite α] : TextII.CountablyInfinite α := by
  Hint (strict := true) "αから自然数への単射を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Countable.exists_injective_nat {α} with ⟨f, hf⟩`"
  rcases Countable.exists_injective_nat α with ⟨f, hf⟩
  Hint (strict := true) "第18回で証明した定理を二方向の単射に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.schroederBernstein (Infinite.natEmbedding {α}) {f} (Infinite.natEmbedding {α}).injective {hf} with ⟨g, hg⟩`"
  rcases TextII.schroederBernstein (Infinite.natEmbedding α) f (Infinite.natEmbedding α).injective hf with ⟨g, hg⟩
  Hint (strict := true) "全単射をEquivにまとめます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨Equiv.ofBijective {g} {hg}⟩`"
  exact ⟨Equiv.ofBijective g hg⟩

NewDefinition Infinite.natEmbedding

Conclusion "
### 証明を振り返る
可算性から自然数への単射があり、無限性から逆向きにも単射が取れます。両方向の比較がそろうので自然数と等濃です。
"
