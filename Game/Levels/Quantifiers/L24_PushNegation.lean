import Game.Topics.Quantifiers

World "Quantifiers"
Level 24
Title "否定の自動変形：push Not"

Introduction "
量化の否定法則を理解した後で、自動化を試します。Mathlibの新しい記法 push Not を使い、仮定の否定を内側へ移します。
"

/-- 否定の自動変形：push Not。 -/
Statement {α : Type*} (P : α → Prop) (h : ¬ (∀ x : α, P x)) : ∃ x : α, ¬ P x := by
  Hint (strict := true) "全称命題を否定している仮定に注目します。否定を量化記号の内側に移しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`push Not at {h}`"
  push Not at h
  Hint (strict := true) "変換後の仮定が、求める反例の存在をすでに述べています。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}`"
  exact h

NewTactic push

Conclusion "
### 証明を振り返る
自動化は変形を実行する手段です。なぜその変形が正しいかは第19問で確認済みです。
"
