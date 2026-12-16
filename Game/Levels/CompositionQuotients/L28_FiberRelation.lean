import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 28
Title "補充：同じ値を取る入力の同値関係"

Introduction "写像 f に対して同じ値を取ることを同値関係にします。fiberSetoid の iseqv は等号の三つの性質で証明されています。"

/-- 補充：同じ値を取る入力の同値関係。 -/
Statement {α β : Type*} (f : α → β) (a b : α) : (TextII.fiberSetoid f).r a b ↔ f a = f b := by
  Hint "同値関係の定義を確認します。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.fiberSetoid
NewTheorem TextII.exercise16_6

Conclusion "同じ出力に向かう入力を一つにまとめます。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 同値関係の定義を確認します。 Lean：`rfl`"
