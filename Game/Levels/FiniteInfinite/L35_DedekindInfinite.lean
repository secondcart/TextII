import Game.Doc.CoreObjects
import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 35
Title "Dedekind 無限なら無限"

Introduction "
自分自身の真部分集合との全単射を持つ集合を **Dedekind 無限** といいます。第27問の結果から、こうした集合が有限だとすると何が起きますか。ここでは真部分集合への単射だけで十分だという定理を使います。
"

/-- Dedekind 無限なら無限。 -/
Statement {α : Type*} (S : Set α) (hS : S ≠ Set.univ) (e : α ≃ S) : Infinite α := by
  Hint "全単射から単射性を取り出して無限性の定理を適用します。"
  Hint (hidden := true) "入力例　`exact Infinite.of_injective_to_set {hS} {e}.injective`"
  exact Infinite.of_injective_to_set hS e.injective

NewDefinition Infinite
NewTheorem TextII.evensProper Infinite.of_injective_to_set

Conclusion "
### 証明を振り返る
全体が有限なら、真部分集合との全単射は第27問に反します。したがって Dedekind 無限なら無限です。逆向きはここでは扱いません。

Lean の `Infinite.of_injective_to_set` は単射性だけでこの結論を導きます。`#print axioms TextII.dedekindInfinite` で調べると、この補題を通じて `propext`、`Classical.choice`、`Quot.sound` に依存しています。
"
