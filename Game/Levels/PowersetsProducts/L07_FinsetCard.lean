import Game.Doc.FinsetInsert
import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 7
Title "有限集合では重複を数えない"

Introduction "
`Finset α` は有限集合の型、`A.card` はその要素数です。等号を判定できる型 `[DecidableEq α]` では `insert a A` と書いて新しい元を加えられます。すでに入っている元なら集合は変わりません。例えば 1, 1, 2, 3 を列挙しても異なる元は三つです。今回は具体的な数によらず、重複を加えても要素数が変わらないことを示します。
"

/-- 有限集合では重複を数えない。 -/
Statement {α : Type*} [DecidableEq α] (A : Finset α) (a : α) (ha : a ∈ A) : (insert a A).card = A.card := by
  Hint (strict := true) "すでに属している元を加えた有限集合と、元の集合との等号を先に示します。"
  Hint (hidden := true) (strict := true) "入力例　`have he : insert {a} {A} = {A} := Finset.insert_eq_of_mem {ha}`"
  have he : insert a A = A := Finset.insert_eq_of_mem ha
  Hint "集合の等号で左辺を書き換えると、両側で同じ集合の要素数を数えることになります。"
  Hint (hidden := true) "入力例　`rw [{he}]`"
  rw [he]

NewDefinition Finset Finset.card Insert.insert
NewTheorem Finset.insert_eq_of_mem

Conclusion "
### 証明を振り返る
a が既に A に入っているなら、a を加えても元は増えず集合は A のままです。集合の等号を要素数の式に代入すると、要素数も同じになります。
"
