import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 43
Title "Fin n への適用"

Introduction "
有限集合から自分自身への写像では、一対一に割り当てて漏れを作ることはできません。自然数の後者写像と比べましょう。

有限型一般について証明した定理を Fin n に適用します。
"

/-- Fin n への適用。 -/
Statement (n : ℕ) (f : Fin n → Fin n) (hf : Function.Injective f) : Function.Surjective f := by
  Hint (strict := true) "Fin {n} の有限性は型クラスから推論されます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.finiteSelfSurjective {f} {hf}`"
  exact TextII.finiteSelfSurjective f hf

NewTheorem TextII.finiteSelfSurjective

Conclusion "
### 紙の証明
Fin n は n 個の元を持つ有限な型である。同じ型への単射なので、有限集合上の単射が全射になるという結果を適用できる。n = 0 の場合も、取り残される元はない。
"
