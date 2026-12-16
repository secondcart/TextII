import Game.Topics.SetFamilies

World "SetFamilies"
Level 11
Title "空の添字型：共通部分は全体集合"

Introduction "空の共通部分は空集合ではなく型全体です。満たすべき所属条件が一つもないため、任意の元が属します。"

/-- 空の添字型：共通部分は全体集合。表示された命題を証明してください。 -/
Statement {α ι : Type*} [IsEmpty ι] (A : ι → Set α) : (⋂ i, A i) = Set.univ := by
  Hint "対象の等しさを成分ごとの条件に帰着する。"
  Hint (hidden := true) "`ext x` で外延性を利用します。"
  ext x
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [Set.mem_iInter]` で全称量化にします。"
  rw [Set.mem_iInter]
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (∀ i, x ∈ A i) ↔ True` で全体集合を展開します。"
  change (∀ i, x ∈ A i) ↔ True
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で左辺を仮定します。"
  intro h
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact True.intro` で True を示します。"
  exact True.intro
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro h`。"
  intro h
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro i` で任意の添字を取ると仮定します。"
  intro i
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact False.elim (IsEmpty.false {i})` で矛盾から所属を導きます。"
  exact False.elim (IsEmpty.false i)

Conclusion "全称命題は反例が存在しないため成立します。Leanでは型全体が基準です。\n\n### 証明の流れとLeanの対応\n1. 対象の等しさを成分ごとの条件に帰着する。 Lean：`ext x`\n2. 等式または同値を用いて書き換える。 Lean：`rw [Set.mem_iInter]`\n3. 定義上等しい具体的な式に読み替える。 Lean：`change (∀ i, x ∈ A i) ↔ True`\n4. 結論を構成する条件を個別に示す。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n6. 得られた証明を現在の結論に適用する。 Lean：`exact True.intro`\n7. 仮定を置くか、任意の対象を固定する。 Lean：`intro h`\n8. 仮定を置くか、任意の対象を固定する。 Lean：`intro i`\n9. 得られた証明を現在の結論に適用する。 Lean：`exact False.elim (IsEmpty.false i)`"
