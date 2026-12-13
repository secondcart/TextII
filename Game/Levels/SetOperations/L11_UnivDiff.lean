import Game.Topics.SetOperations

World "SetOperations"
Level 11
Title "全体型と相対補集合"

Introduction "Set.univ は型 α のすべての元からなる集合で、所属条件は True です。集合の外延性から証明します。"

/-- 全体型と相対補集合。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Set α) : (Set.univ : Set α) \ A = Aᶜ := by
  Hint "`ext x` で任意の元について所属条件を比較します。"
  ext x
  Hint "`change (True ∧ {x} ∉ A) ↔ {x} ∉ A` と展開します。"
  change (True ∧ x ∉ A) ↔ x ∉ A
  Hint "`constructor` で同値を二方向に分けます。"
  constructor
  Hint "`intro h` で左辺を仮定します。"
  intro h
  Hint "`exact {h}.2` で非所属を取り出します。"
  exact h.2
  Hint "逆方向です。`intro h`。"
  intro h
  Hint "`exact ⟨True.intro, {h}⟩` で型全体への所属と非所属を組み立てます。"
  exact ⟨True.intro, h⟩

NewDefinition Set.univ

Conclusion "相対補集合で全体集合を Set.univ に取ったものが Lean の補集合です。"
