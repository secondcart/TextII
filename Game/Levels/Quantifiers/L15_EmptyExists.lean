import Game.Topics.Quantifiers

World "Quantifiers"
Level 15
Title "空集合についての存在命題"

Introduction "
空集合に条件を満たす元があると仮定します。所属だけで矛盾が得られます。
"

/-- 空集合についての存在命題。表示された命題を証明してください。 -/
Statement {α : Type*} (P : α → Prop) : ¬ (∃ x ∈ (∅ : Set α), P x) := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で存在を仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨x, hx, hp⟩` で証人と所属を得ます。"
  rcases h with ⟨x, hx, hp⟩
  Hint "定義上等しい具体的な式に読み替える。"
  Hint (hidden := true) "`change False at {hx}` で所属の定義を明示します。"
  change False at hx
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hx}` で矛盾します。"
  exact hx

Conclusion "
存在量化は空集合では常に偽です。命題4.3は空集合を除外しなくても成り立ちます。
"
