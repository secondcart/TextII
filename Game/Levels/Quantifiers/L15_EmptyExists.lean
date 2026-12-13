import Game.Topics.Quantifiers

World "Quantifiers"
Level 15
Title "空集合についての存在命題"

Introduction "
空集合に条件を満たす元があると仮定します。所属だけで矛盾が得られます。
"

/-- 空集合についての存在命題。表示された命題を証明してください。 -/
Statement {α : Type*} (P : α → Prop) : ¬ (∃ x ∈ (∅ : Set α), P x) := by
  Hint "`intro h` で存在を仮定します。"
  intro h
  Hint "`rcases {h} with ⟨x, hx, hp⟩` で証人と所属を得ます。"
  rcases h with ⟨x, hx, hp⟩
  Hint "`change False at {hx}` で所属の定義を明示します。"
  change False at hx
  Hint "`exact {hx}` で矛盾します。"
  exact hx

Conclusion "
存在量化は空集合では常に偽です。命題4.3は空集合を除外しなくても成り立ちます。
"
