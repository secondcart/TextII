import Game.Topics.Sets

World "Sets"
Level 7
Title "部分集合の定義"

Introduction "
部分集合は制限付き全称量化です。左辺の包含を仮定 `h` とすると、元 `x` は所属の証明 `hx : x ∈ A` から Lean が読み取れるため、`h hx` と渡します。右辺の全称命題を仮定 `h` とした場合には、元を先に指定して `h x hx` と渡します。
"

/-- 部分集合の定義。 -/
Statement {α : Type*} (A B : Set α) : (A ⊆ B) ↔ (∀ x : α, x ∈ A → x ∈ B) := by
  Hint "包含記号と、元ごとに述べた含意の間を往復します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "A が B に含まれると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "A に属する元を一つ取り、B にも入るか調べましょう。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "包含の仮定に A への所属を渡すと、元は所属の式から特定されます。"
  Hint (hidden := true) "入力例　`exact {h} {hx}`"
  exact h hx
  Hint "今度はすべての元についての含意を受け取ります。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "包含を示すため、A の元とその所属の証明を取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "全称命題には、元を先に、A への所属を後に渡します。"
  Hint (hidden := true) "入力例　`exact {h} {x} {hx}`"
  exact h x hx

Conclusion "
### 証明を振り返る
包含 A ⊆ B は、任意の元について A への所属から B への所属を導けることです。元を一つずつ追えるので、A が無限集合でも同じ定義を使えます。
"
