import Game.Metadata

/-- `change 式` は現在のゴールと定義上同じ式に書き換えます。 -/
TacticDoc change
/-- `apply h` は h の結論が現在のゴールに合うとき、その前提を新しいゴールにします。 -/
TacticDoc apply
/-- `left` は選言の左側を証明する方針を選びます。右側の偽性を主張するわけではありません。 -/
TacticDoc left
/-- `right` は選言の右側を証明する方針を選びます。 -/
TacticDoc right
/-- `by_cases hp : P` は P が成り立つ場合と成り立たない場合に分けます。ここでは任意の命題 `P` に対し、古典論理の排中律を使って場合分けします。 -/
TacticDoc by_cases
/-- `Classical.em P : P ∨ ¬ P`

排中律です。`rcases Classical.em P with hp | hnp` とすると、`hp : P` の場合と `hnp : ¬ P` の場合に分かれます。どちらが成り立つかを計算する手続きは与えません。 -/
TheoremDoc Classical.em as "排中律（Classical.em）"
/-- `simp [hp, hq]` は指定した仮定と簡約規則を用いて式を簡約します。 -/
TacticDoc simp
/-- `rw [h]` は等式または同値 h で左から右へ書き換えます。 -/
TacticDoc rw
/-- `not_lt : ¬ a < b ↔ b ≤ a`

線形順序で使えます。`h : ¬ a < b` に `rw [not_lt] at h` を使うと `h : b ≤ a` になります。等号を含むことに注意しましょう。 -/
TheoremDoc not_lt as "狭義不等式の否定（not_lt）"

/-- `Or.inl : P → P ∨ Q`

`hp : P` があるとき、`exact Or.inl hp` で左側の証明を使って選言を示せます。`left` に続けて `exact hp` と入力しても同じです。 -/
TheoremDoc Or.inl as "Or.inl"
/-- `Or.inr : Q → P ∨ Q`

`hq : Q` があるとき、`exact Or.inr hq` で右側の証明を使って選言を示せます。`right` に続けて `exact hq` と入力しても同じです。 -/
TheoremDoc Or.inr as "Or.inr"
