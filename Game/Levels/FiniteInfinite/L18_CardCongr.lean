import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 18
Title "既存定理による要素数の一致"

Introduction "
第16問で帰納法を使って示したことは、Mathlib の定理ではどう書けるでしょうか。今度は番号の型に限らず、列挙データを持つ任意の二つの型を比べます。
"

/-- 既存定理による要素数の一致。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) : Fintype.card α = Fintype.card β := by
  Hint "全単射による要素数の一致を既存定理で得ます。"
  Hint (hidden := true) "入力例　`exact Fintype.card_congr {e}`"
  exact Fintype.card_congr e

NewTheorem TextII.numberingUnique Fintype.card_congr

Conclusion "
### 紙の証明
一方の元に順に付けた番号を、全単射を通して他方の元に移します。単射なので同じ元に二つの番号が付かず、全射なので番号のない元もありません。第17問の一意性から個数は一致します。これを一度に使えるのが `Fintype.card_congr` です。
"
