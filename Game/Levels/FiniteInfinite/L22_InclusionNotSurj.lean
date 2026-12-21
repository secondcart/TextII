import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 22
Title "真部分集合の包含写像は全射でない"

Introduction "
包含写像が全射なら、全体の任意の元について何が言えますか。`hS : S ≠ Set.univ` と矛盾することを、有限性を仮定せずに示します。
"

/-- 真部分集合の包含写像は全射でない。 -/
Statement {α : Type*} (S : Set α) (hS : S ≠ Set.univ) : ¬ Function.Surjective (TextII.inclusion S) := by
  Hint "全射性を仮定します。"
  Hint (hidden := true) "入力例　`intro hs`"
  intro hs
  Hint "{S} が全体集合だと示せば矛盾します。"
  Hint (hidden := true) "入力例　`apply {hS}`"
  apply hS
  Hint "外延性で、任意の元が両辺に属する条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "同値を二方向に分けます。最初は `{x} ∈ {S} → {x} ∈ Set.univ` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "左辺への所属を仮定します。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "目標は `{x} ∈ Set.univ` です。真の命題を証明します。"
  Hint (hidden := true) "入力例　`exact True.intro`"
  exact True.intro
  Hint "逆方向の仮定を取ります。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "全射性から {x} に対応する {S} の元を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hs} {x} with ⟨y, hy⟩`"
  rcases hs x with ⟨y, hy⟩
  Hint "{x} を `{y}.val` に書き換えます。"
  Hint (hidden := true) "入力例　`rw [← {hy}]`"
  rw [← hy]
  Hint "{y} が {S} に属することを利用します。"
  Hint (hidden := true) "入力例　`exact {y}.property`"
  exact y.property

NewTheorem TextII.subsetCardLe

Conclusion "
### 証明を振り返る
もし包含写像が全射なら、任意の x が S のある元の値です。したがって x 自身も S に属します。外延性から `S = Set.univ` となり、真部分集合だという仮定に矛盾します。
"
