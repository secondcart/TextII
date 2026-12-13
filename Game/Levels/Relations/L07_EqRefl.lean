import Game.Topics.Relations

World "Relations"
Level 7
Title "等号の反射性"

Introduction "RelRefl R は任意の a について R a a が成立することです。fun a b : α => a = b は等号を関係として表す関数です。"

/-- 等号の反射性。表示された命題を証明してください。 -/
Statement {α : Type*} : TextII.RelRefl (fun a b : α => a = b) := by
  Hint "`unfold TextII.RelRefl` で反射性の定義を展開します。"
  unfold TextII.RelRefl
  Hint "任意の a を導入します。"
  intro a
  Hint "a = a は反射律で成立します。"
  rfl

NewDefinition TextII.RelRefl

Conclusion "反射性は全称命題の証明です。"
