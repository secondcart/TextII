import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 43
Title "Fin n の自己単射は全射"

Introduction "
第42問の型を `Fin n` にすると、有限性の証明を自分で渡す必要はありますか。第3問で Lean が見つけた型クラスの情報を思い出してください。
"

/-- Fin n の自己単射は全射。 -/
Statement (n : ℕ) (f : Fin n → Fin n) (hf : Function.Injective f) : Function.Surjective f := by
  Hint "`Fin {n}` の有限性は型クラスから推論されます。"
  Hint (hidden := true) "入力例　`exact TextII.finiteSelfSurjective {f} {hf}`"
  exact TextII.finiteSelfSurjective f hf

NewTheorem TextII.finiteSelfSurjective

Conclusion "
### 紙の証明
`Fin n` は n 個の元を持つ有限な型です。出発点と行き先が同じ型なので、第42問を適用できます。n が 0 の場合も、行き先に取り残される元はありません。Lean の証明は第42問で使った排中律と古典的選択を引き継ぎます。
"
