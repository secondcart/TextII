import Game.Topics.Relations

World "Relations"
Level 7
Title "等号の反射性"

Introduction "RelRefl R は任意の a について R a a が成立することです。fun a b : α => a = b は等号を関係として表す関数です。"

/-- 等号の反射性。表示された命題を証明してください。 -/
Statement {α : Type*} : TextII.RelRefl (fun a b : α => a = b) := by
  Hint "定義を展開する。"
  Hint (hidden := true) "`unfold TextII.RelRefl` で反射性の定義を展開します。"
  unfold TextII.RelRefl
  Hint "任意の a を導入します。"
  Hint (hidden := true) "入力例：`intro a`。変数名は画面に合わせてください。"
  intro a
  Hint "a = a は反射律で成立します。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.RelRefl

Conclusion "反射性は全称命題の証明です。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 Lean：`unfold TextII.RelRefl`\n2. 仮定を置くか、任意の対象を固定する。 任意の a を導入します。 Lean：`intro a`\n3. 両辺が定義上等しいことを確認する。 a = a は反射律で成立します。 Lean：`rfl`"
