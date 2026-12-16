import Game.Topics.Quantifiers

World "Quantifiers"
Level 6
Title "制限付き全称量化：正の実数"

Introduction "
集合 {x : ℝ | 0 < x} は正の実数全体です。全称量化では集合への所属を仮定し、そのとき条件が成り立つことを示します。
"

/-- 制限付き全称量化：正の実数。 -/
Statement : ∀ x ∈ ({x : ℝ | 0 < x}), 0 ≤ x := by
  Hint (strict := true) "正の実数の集合に属する元を、その所属の仮定と一緒に取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "集合に入る条件を書き下すと、0 より大きいという不等式になります。"
  Hint (hidden := true) (strict := true) "入力例　`change 0 < {x} at {hx}`"
  change 0 < x at hx
  Hint (strict := true) "0 より大きいなら 0 以上でもあります。等号を許す形に弱めましょう。"
  Hint (hidden := true) (strict := true) "入力例　`exact le_of_lt {hx}`"
  exact le_of_lt hx

NewTheorem le_of_lt

Conclusion "
### 証明を振り返る
正の実数の集合に入る x は 0 < x を満たすので 0 ≤ x です。制限付き全称命題では、集合の外の元に対してこの結論を要求しません。
"
