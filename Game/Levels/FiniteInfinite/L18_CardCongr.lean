import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 18
Title "既存定理による要素数の一致"

Introduction "
要素数の一意性の数学的な証明を済ませたので、Mathlibの既存定理を利用する別解も学びます。
"

/-- 既存定理による要素数の一致。 -/
Statement {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) : Fintype.card α = Fintype.card β := by
  Hint (strict := true) "全単射による要素数の一致を既存定理で得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Fintype.card_congr {e}`"
  exact Fintype.card_congr e

NewTheorem TextII.numberingUnique Fintype.card_congr

Conclusion "
### 紙の証明
有限な二つの型の間の全単射は、一方の元を一つずつ数える順序を他方へ移す。重複も漏れもないから両者の元の個数は一致する。これを表すのが `Fintype.card_congr` である。
"
