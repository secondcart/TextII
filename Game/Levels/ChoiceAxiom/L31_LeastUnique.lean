import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 31
Title "演習24.3(4)-B：反対称性から最小元は一意"

Introduction "演習24.3(4)-B：反対称性から最小元は一意。仮定と証明目標を確認しましょう。"

/-- 演習24.3(4)-B：反対称性から最小元は一意。 -/
Statement {α : Type*} (r : α → α → Prop) (hanti : TextII.RelAntisymm r) (S : Set α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hminA : ∀ x ∈ S, r a x) (hminB : ∀ x ∈ S, r b x) : a = b := by
  Hint "a の最小性を b に適用します。"
  have hab : r a b := hminA b hb
  Hint "b の最小性を a に適用します。"
  have hba : r b a := hminB a ha
  Hint "反対称性から等号が従います。"
  exact hanti a b hab hba

NewTheorem TextII.leastChoiceValid

Conclusion "演習24.3(4)-B：反対称性から最小元は一意を証明できました。"
