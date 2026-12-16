import Game.Metadata

/-- `change 式` は現在のゴールと定義上同じ式に書き換えます。 -/
TacticDoc change
/-- `apply h` は h の結論が現在のゴールに合うとき、その前提を新しいゴールにします。 -/
TacticDoc apply
/-- `left` は選言の左側を証明する方針を選びます。右側の偽性を主張するわけではありません。 -/
TacticDoc left
/-- `right` は選言の右側を証明する方針を選びます。 -/
TacticDoc right
/-- `by_cases hp : P` は P が成り立つ場合と成り立たない場合に分けます。任意の命題では古典論理を利用できます。 -/
TacticDoc by_cases
/-- `simp [hp, hq]` は指定した仮定と簡約規則を用いて式を簡約します。 -/
TacticDoc simp
/-- `rw [h]` は等式または同値 h で左から右へ書き換えます。 -/
TacticDoc rw
/-- `not_lt` は線形順序における `¬ a < b ↔ b ≤ a` を表します。 -/
TheoremDoc not_lt as "狭義不等式の否定（not_lt）"

/-- 左側の証明から選言を構成します。 -/
TheoremDoc Or.inl as "Or.inl"
/-- 右側の証明から選言を構成します。 -/
TheoremDoc Or.inr as "Or.inr"
