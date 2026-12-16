import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 28
Title "補充：同じ値を取る入力の同値関係"

Introduction "
写像 f に対して同じ値を取ることを同値関係にします。fiberSetoid の iseqv は等号の三つの性質で証明されています。
"

/-- 補充：同じ値を取る入力の同値関係。 -/
Statement {α β : Type*} (f : α → β) (a b : α) : (TextII.fiberSetoid f).r a b ↔ f a = f b := by
  Hint (strict := true) "同値関係の定義を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.fiberSetoid
NewTheorem TextII.exercise16_6

Conclusion "
### 証明を振り返る
f の値が等しいという関係は、出力の等号から反射性・対称性・推移性を受け継ぎます。一つの類には同じ出力の入力がすべて集まります。
"
