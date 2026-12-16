import Game.Topics.Sets

World "Sets"
Level 7
Title "部分集合の定義"

Introduction "
部分集合は制限付き全称量化です。Lean の包含では対象 x は暗黙引数ですが、右辺では明示引数です。
"

/-- 部分集合の定義。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) : (A ⊆ B) ↔ (∀ x : α, x ∈ A → x ∈ B) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で同値の二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "順方向で包含を仮定します。`intro h`。"
  intro h
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x hx` で任意の元と所属を導入します。"
  intro x hx
  Hint "包含の暗黙引数は Lean が推論します。。"
  Hint (hidden := true) "包含の暗黙引数は Lean が推論します。`exact {h} {hx}`。"
  exact h hx
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向で全称命題を仮定します。`intro h`。"
  intro h
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x hx` で包含の定義に従います。"
  intro x hx
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "右辺では x が明示引数です。`exact {h} {x} {hx}`。"
  exact h x hx

Conclusion "
包含は、左の集合の任意の元が右にも属するという含意です。
"
