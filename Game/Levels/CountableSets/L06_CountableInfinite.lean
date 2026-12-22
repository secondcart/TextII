import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 6
Title "可算かつ無限なら可算無限"

Introduction "
可算な型 α が無限だとも分かっています。第18回の Schröder–Bernstein の定理に渡す二方向の単射を、どちらの仮定からそれぞれ得られますか。
"

/-- 可算かつ無限なら可算無限。 -/
Statement (α : Type*) [Countable α] [Infinite α] : TextII.CountablyInfinite α := by
  Hint (strict := true) "可算性から得られるのは、どちら向きの単射でしょうか。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Countable.exists_injective_nat {α} with ⟨f, hf⟩`"
  rcases Countable.exists_injective_nat α with ⟨f, hf⟩
  Hint (strict := true) "逆向きには `Infinite.natEmbedding` を使えます。第18回第26問の二つの入力をそろえましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.schroederBernstein (Infinite.natEmbedding {α}) {f} (Infinite.natEmbedding {α}).injective {hf} with ⟨g, hg⟩`"
  rcases TextII.schroederBernstein (Infinite.natEmbedding α) f (Infinite.natEmbedding α).injective hf with ⟨g, hg⟩
  Hint "全単射性の証明に `Equiv.ofBijective` を使って、逆写像を備えた対応を作ります。"
  Hint (hidden := true) "入力例　`exact ⟨Equiv.ofBijective {g} {hg}⟩`"
  exact ⟨Equiv.ofBijective g hg⟩

NewDefinition Infinite.natEmbedding

Conclusion "
### 証明を振り返る
可算性から α を ℕ に、`Infinite.natEmbedding α` で ℕ を α に埋め込みます。二方向の単射から全単射を作り、`Equiv.ofBijective` で逆写像を備えた対応にします。この Lean の構成は古典的選択を使います。
"
