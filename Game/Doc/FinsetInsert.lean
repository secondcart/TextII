import GameApi

/-- `insert a A` は有限集合 A に元 a を加えた有限集合です。`x ∈ insert a A ↔ x = a ∨ x ∈ A` と表せます。a がすでに A に属しているときは `Finset.insert_eq_of_mem ha` によって `insert a A = A` が得られます。有限集合の挿入では元の等号を判定できることが必要です。 -/
DefinitionDoc Insert.insert as "insert" insert "insert"
