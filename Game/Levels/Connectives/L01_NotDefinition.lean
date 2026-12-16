import Game.Topics.Connectives

World "Connectives"
Level 1
Title "否定の定義と矛盾"

Introduction "
`¬ P` は定義上 `P → False` です。否定を証明するには、その中身を仮定して `False` を示します。今回は P とその否定が同時に成り立たないことを証明します。`False` は命題で、`false` は Bool の値です。
"

/-- 否定の定義と矛盾。表示された命題を証明してください。 -/
Statement (P : Prop) : ¬ (P ∧ ¬ P) := by
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change (P ∧ ¬ P) → False` で否定の定義を明示します。"
  change (P ∧ ¬ P) → False
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で連言を仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨hp, hnp⟩` で二つの仮定を取り出します。"
  rcases h with ⟨hp, hnp⟩
  Hint "は P → False です。 でゴールを P にします。"
  Hint (hidden := true) "`{hnp} : ¬ P` は P → False です。`apply {hnp}` でゴールを P にします。"
  apply hnp
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hp}` で P を示します。"
  exact hp

NewTactic change apply

Conclusion "
否定が目標なら `intro`、否定の仮定がありゴールが False なら `apply` を考えます。最初の `change` は定義上同じ式への書き換えで、省略しても証明できます。
"
