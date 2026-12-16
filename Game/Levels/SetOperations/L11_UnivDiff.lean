import Game.Topics.SetOperations

World "SetOperations"
Level 11
Title "全体型と相対補集合"

Introduction "Set.univ は型 α のすべての元からなる集合で、所属条件は True です。集合の外延性から証明します。"

/-- 全体型と相対補集合。表示された命題を証明してください。 -/
Statement {α : Type*} (A : Set α) : (Set.univ : Set α) \ A = Aᶜ := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で任意の元について所属条件を比較します。"
  ext x
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (True ∧ {x} ∉ A) ↔ {x} ∉ A` と展開します。"
  change (True ∧ x ∉ A) ↔ x ∉ A
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で同値を二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で左辺を仮定します。"
  intro h
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {h}.2` で非所属を取り出します。"
  exact h.2
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro h`。"
  intro h
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact ⟨True.intro, {h}⟩` で型全体への所属と非所属を組み立てます。"
  exact ⟨True.intro, h⟩

NewDefinition Set.univ

Conclusion "相対補集合で全体集合を Set.univ に取ったものが Lean の補集合です。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n2. 定義上等しい具体的な式に読み替える。 Lean：`change (True ∧ x ∉ A) ↔ x ∉ A`\n3. 結論を構成する条件を個別に示す。 Lean：`constructor`\n4. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n5. 得られた証明を現在の結論に適用する。 Lean：`exact h.2`\n6. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n7. 得られた証明を現在の結論に適用する。 Lean：`exact ⟨True.intro, h⟩`"
