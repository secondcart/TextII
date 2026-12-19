import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 8
Title "一点集合は有限集合の冪集合に属するか"

Introduction "
`TextII.two` は自然数 1 と 2 からなる有限集合です。`A.powerset` も有限集合で、元は A の有限部分集合です。第4問と同様に、一点集合への所属を等号に直して考えます。
"

/-- 一点集合は有限集合の冪集合に属するか。 -/
Statement (n : ℕ) (hn : n ∈ TextII.two) : ({n} : Finset ℕ) ∈ TextII.two.powerset := by
  Hint "有限集合の冪集合への所属を、有限集合どうしの包含に書き換えます。"
  Hint (hidden := true) "入力例　`rw [Finset.mem_powerset]`"
  rw [Finset.mem_powerset]
  Hint "一点集合の任意の元と、その集合への所属を仮定しましょう。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "一点集合の所属条件はその元との等号です。仮定を書き換えます。"
  Hint (hidden := true) "入力例　`rw [Finset.mem_singleton] at {hx}`"
  rw [Finset.mem_singleton] at hx
  Hint "得られた等号で元を置き換えましょう。"
  Hint (hidden := true) "入力例　`subst {x}`"
  subst x
  Hint "元の有限集合への所属は、最初から与えられています。"
  Hint (hidden := true) "入力例　`exact {hn}`"
  exact hn

NewDefinition TextII.two Finset.powerset
NewTheorem Finset.mem_powerset Finset.mem_singleton

Conclusion "
### 証明を振り返る
一点集合の元は n だけです。n がもとの有限集合に属するなら一点集合はその部分集合になり、冪集合の元になります。
"
