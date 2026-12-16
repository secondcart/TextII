import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 30
Title "演習24.3(4)-A：最小元を選ぶと選択関数になる"

Introduction "演習24.3(4)-A：最小元を選ぶと選択関数になる。仮定と証明目標を確認しましょう。"

/-- 演習24.3(4)-A：最小元を選ぶと選択関数になる。 -/
Statement {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.leastChoice r hw A hA) := by
  Hint "任意の添字を取ります。"
  Hint (hidden := true) "入力例：`intro i`。変数名は画面に合わせてください。"
  intro i
  Hint "選んだ最小元が集合に属することを使います。"
  Hint (hidden := true) "入力例：`exact (TextII.leastChoiceSpec r hw A hA i).1`。変数名は画面に合わせてください。"
  exact (TextII.leastChoiceSpec r hw A hA i).1

NewTheorem TextII.leastChoiceSpec

Conclusion "演習24.3(4)-A：最小元を選ぶと選択関数になるを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の添字を取ります。 Lean：`intro i`\n2. 得られた証明を現在の結論に適用する。 選んだ最小元が集合に属することを使います。 Lean：`exact (TextII.leastChoiceSpec r hw A hA i).1`"
