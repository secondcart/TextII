import GameApi

/-- `Insert.insert : α → Finset α → Finset α`

有限集合で使う場合の型です。`[DecidableEq α]` があれば、`insert a A` は有限集合 A に元 a を加えた有限集合です。`x ∈ insert a A ↔ x = a ∨ x ∈ A` と表せます。a がすでに A に属しているときは `Finset.insert_eq_of_mem ha` によって `insert a A = A` が得られます。 -/
DefinitionDoc Insert.insert as "insert" insert "insert"
