import Game.Topics.SetFamilies

World "SetFamilies"
Level 9
Title "共通部分は各集合に含まれる"

Introduction "
今度はすべての添字で成立する所属条件があります。第7問と同じ考え方で、指定された添字についての包含を示しましょう。
"

/-- 共通部分は各集合に含まれる。 -/
Statement {α ι : Type*} (A : ι → Set α) (j : ι) : (⋂ i, A i) ⊆ A j := by
  Hint "共通部分に属する任意の元を固定します。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "共通部分への所属を、添字を与えるとその集合への所属が得られる形に直します。"
  Hint (hidden := true) "入力例　`rw [Set.mem_iInter] at {hx}`"
  rw [Set.mem_iInter] at hx
  Hint "包含の行き先は j 番目の集合です。その添字だけ仮定に代入しましょう。"
  Hint (hidden := true) "入力例　`exact {hx} {j}`"
  exact hx j

Conclusion "
### 証明を振り返る
一つの添字 j があるとき、共通部分の元は特に j 番目の集合にも入ります。逆向きの包含は、ほかの集合がその元を含まない場合に失敗します。
"
