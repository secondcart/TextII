import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 20
Title "有限集合の部分集合は有限"

Introduction "
第19問の包含写像の行き先が有限なら、出発点の S も有限と言えるでしょうか。単射を通して、どちらの側に有限性を移せるか考えましょう。
"

/-- 有限集合の部分集合は有限。 -/
Statement {α : Type*} [Finite α] (S : Set α) : Finite S := by
  Hint "有限性の既存定理に包含写像と単射性を渡します。"
  Hint (hidden := true) "入力例　`exact Finite.of_injective (TextII.inclusion {S}) (TextII.inclusionInjective {S})`"
  exact Finite.of_injective (TextII.inclusion S) (TextII.inclusionInjective S)

NewTheorem TextII.inclusionInjective Finite.of_injective

Conclusion "
### 紙の証明
部分集合 S の元を全体の中の同じ値に送ります。値が同じなら S の元としても等しいので、この写像は単射です。有限な全体の中で異なる場所を占められる元は有限個です。したがって S も有限です。
"
