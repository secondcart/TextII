import Game.Topics.Quantifiers

World "Quantifiers"
Level 24
Title "否定の自動変形：push Not"

Introduction "
量化の否定法則を理解した後で、自動化を試します。Mathlibの新しい記法 push Not を使い、仮定の否定を内側へ移します。
"

/-- 否定の自動変形：push Not。表示された命題を証明してください。 -/
Statement {α : Type*} (P : α → Prop) (h : ¬ (∀ x : α, P x)) : ∃ x : α, ¬ P x := by
  Hint "否定などを内側に移す。"
  Hint (hidden := true) "`push Not at {h}` で仮定の全称量化の否定を存在量化に変形します。"
  push Not at h
  Hint "変形された仮定がゴールと一致します。。"
  Hint (hidden := true) "変形された仮定がゴールと一致します。`exact {h}`。"
  exact h

NewTactic push

Conclusion "
自動化は変形を実行する手段です。なぜその変形が正しいかは第19問で確認済みです。
"
