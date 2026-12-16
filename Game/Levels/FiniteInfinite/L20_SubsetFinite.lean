import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 20
Title "有限集合の部分集合は有限"

Introduction "
有限型 α への単射を使って S の有限性を示します。講座と同様、この性質の帰納法ではなく既存の有限型の理論を利用します。
"

/-- 有限集合の部分集合は有限。 -/
Statement {α : Type*} [Finite α] (S : Set α) : Finite S := by
  Hint (strict := true) "有限性の既存定理に包含写像と単射性を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Finite.of_injective (TextII.inclusion {S}) (TextII.inclusionInjective {S})`"
  exact Finite.of_injective (TextII.inclusion S) (TextII.inclusionInjective S)

NewTheorem TextII.inclusionInjective Finite.of_injective

Conclusion "
### 紙の証明
部分集合 S の元から所属の証明を取り去り、元の値を全体の中で読む写像を考える。値が同じなら S の元としても同じなので単射である。有限な全体の中で別々の場所を占める元は有限個しかない。
"
