import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 31
Title "演習24.3(4)-B：反対称性から最小元は一意"

Introduction "演習24.3(4)-B：反対称性から最小元は一意。仮定と証明目標を確認しましょう。"

/-- 演習24.3(4)-B：反対称性から最小元は一意。 -/
Statement {α : Type*} (r : α → α → Prop) (hanti : TextII.RelAntisymm r) (S : Set α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hminA : ∀ x ∈ S, r a x) (hminB : ∀ x ∈ S, r b x) : a = b := by
  Hint (strict := true) "a の最小性を b に適用します。"
  Hint (hidden := true) "入力例：`have hab : r a b := hminA b hb`。変数名は画面に合わせてください。"
  have hab : r a b := hminA b hb
  Hint (strict := true) "b の最小性を a に適用します。"
  Hint (hidden := true) "入力例：`have hba : r b a := hminB a ha`。変数名は画面に合わせてください。"
  have hba : r b a := hminB a ha
  Hint "反対称性から等号が従います。"
  Hint (hidden := true) "入力例：`exact hanti a b hab hba`。変数名は画面に合わせてください。"
  exact hanti a b hab hba

NewTheorem TextII.leastChoiceValid

Conclusion "演習24.3(4)-B：反対称性から最小元は一意を証明できました。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 a の最小性を b に適用します。 Lean：`have hab : r a b := hminA b hb`\n2. 後で利用する中間結果を証明する。 b の最小性を a に適用します。 Lean：`have hba : r b a := hminB a ha`\n3. 得られた証明を現在の結論に適用する。 反対称性から等号が従います。 Lean：`exact hanti a b hab hba`"
