import Game.Topics.SetOperations

World "SetOperations"
Level 7
Title "元の集合は和集合の部分集合"

Introduction "前問と対になる包含です。和集合には A の元がすべて含まれます。"

/-- 元の集合は和集合の部分集合。表示された命題を証明してください。 -/
Statement {α : Type*} (A B : Set α) : A ⊆ A ∪ B := by
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x hx` で A の任意の元を取ります。"
  intro x hx
  Hint "選言の左側を示す。"
  Hint (hidden := true) "`left` で和集合の左側を選びます。"
  left
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {hx}` で所属を示します。"
  exact hx

Conclusion "和集合は元の集合より小さくなりません。等しくなる場合もあります。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 Lean：`intro x hx`\n2. 選言の左側を示す。 Lean：`left`\n3. 得られた証明を現在の結論に適用する。 Lean：`exact hx`"
