import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 7
Title "可算無限なら可算"

Introduction "
第6問の結論から可算性だけを取り出します。与えられた対応は `ℕ ≃ α` です。番号を付けたいときは、どちら向きの写像を使いますか。
"

/-- 可算無限なら可算。 -/
Statement (α : Type*) (h : TextII.CountablyInfinite α) : Countable α := by
  Hint "自然数からαへの全単射を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint "逆向きの単射によって可算性を得ます。"
  Hint (hidden := true) "入力例　`exact Function.Injective.countable {e}.symm.injective`"
  exact Function.Injective.countable e.symm.injective

NewTheorem Function.Injective.countable TextII.countablyInfiniteOfCountable

Conclusion "
### 証明を振り返る
`e : ℕ ≃ α` の逆向き `e.symm` は α の各元に自然数を割り当てます。異なる元には異なる番号が付くので、`Function.Injective.countable` を適用できます。
"
