import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 22
Title "真部分集合の包含写像は全射でない"

Introduction "S ≠ Set.univ は S が型全体の真部分集合であることを表します。"

/-- 真部分集合の包含写像は全射でない。 -/
Statement {α : Type*} (S : Set α) (hS : S ≠ Set.univ) : ¬ Function.Surjective (TextII.inclusion S) := by
  Hint "全射性を仮定します。"
  intro hs
  Hint "S が全体集合だと示せば矛盾します。"
  apply hS
  Hint "集合の外延性を使います。"
  apply Set.ext
  Hint "任意の x を取ります。"
  intro x
  Hint "所属条件の同値を二方向に分けます。"
  constructor
  Hint "左辺への所属を仮定します。"
  intro hx
  Hint "全体集合への所属は常に真です。"
  change True
  Hint "真の命題を証明します。"
  exact True.intro
  Hint "逆方向の仮定を取ります。"
  intro hx
  Hint "全射性から x に対応する S の元を得ます。"
  rcases hs x with ⟨y, hy⟩
  Hint "包含写像の定義を展開します。"
  change y.val = x at hy
  Hint "x を y.val に書き換えます。"
  rw [← hy]
  Hint "y が S に属することを利用します。"
  exact y.property

NewTheorem TextII.subsetCardLe

Conclusion "真部分集合では到達しない元が存在します。"
