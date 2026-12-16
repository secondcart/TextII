import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 22
Title "真部分集合の包含写像は全射でない"

Introduction "
S から全体への包含写像は常に単射です。有限集合では、届かない元が一つあるだけで要素数に厳密な差が生じます。

S ≠ Set.univ は S が型全体の真部分集合であることを表します。
"

/-- 真部分集合の包含写像は全射でない。 -/
Statement {α : Type*} (S : Set α) (hS : S ≠ Set.univ) : ¬ Function.Surjective (TextII.inclusion S) := by
  Hint (strict := true) "全射性を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hs`"
  intro hs
  Hint (strict := true) "{S} が全体集合だと示せば矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hS}`"
  apply hS
  Hint (strict := true) "集合の外延性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "同値を二方向に分けます。最初は `{x} ∈ {S} → {x} ∈ univ` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左辺への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "目標は `{x} ∈ univ` です。真の命題を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`exact True.intro`"
  exact True.intro
  Hint (strict := true) "逆方向の仮定を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "全射性から {x} に対応する {S} の元を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hs} {x} with ⟨y, hy⟩`"
  rcases hs x with ⟨y, hy⟩
  Hint (strict := true) "{x} を {y}.val に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {hy}]`"
  rw [← hy]
  Hint (strict := true) "{y} が {S} に属することを利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {y}.property`"
  exact y.property

NewTheorem TextII.subsetCardLe

Conclusion "
### 証明を振り返る
真部分集合の外には少なくとも一つ元が残ります。その元には包含写像による原像がないため、この写像は全射になりません。
"
