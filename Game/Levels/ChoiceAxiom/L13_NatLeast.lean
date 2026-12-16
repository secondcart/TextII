import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 13
Title "自然数の非空部分集合には最小元がある"

Introduction "HasLeastMembers は最小元の存在だけを表します。整列順序には全順序も必要です。自然数の通常の順序は全順序であり、この条件も満たします。Lean の classical の依存性と ZF 上の証明可能性は区別します。"

/-- 自然数の非空部分集合には最小元がある。 -/
Statement : TextII.HasLeastMembers (fun a b : ℕ => a ≤ b) := by
  Hint "任意の集合への所属の決定可能性を古典的に用意します。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint "非空部分集合 S を取ります。"
  Hint (hidden := true) "入力例：`intro S hS`。変数名は画面に合わせてください。"
  intro S hS
  Hint "条件を満たす最小の自然数とその所属を指定します。"
  Hint (hidden := true) "入力例：`refine ⟨Nat.find hS, Nat.find_spec hS, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨Nat.find hS, Nat.find_spec hS, ?_⟩
  Hint "S の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "Nat.find の最小性を使います。"
  Hint (hidden := true) "入力例：`exact Nat.find_min' hS hx`。変数名は画面に合わせてください。"
  exact Nat.find_min' hS hx

NewDefinition TextII.HasLeastMembers
NewTheorem TextII.finiteChoice

Conclusion "自然数の非空部分集合には最小元があるを証明できました。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 任意の集合への所属の決定可能性を古典的に用意します。 Lean：`classical`\n2. 仮定を置くか、任意の対象を固定する。 非空部分集合 S を取ります。 Lean：`intro S hS`\n3. 現在のゴールに対応する証明操作を行う。 条件を満たす最小の自然数とその所属を指定します。 Lean：`refine ⟨Nat.find hS, Nat.find_spec hS, ?_⟩`\n4. 仮定を置くか、任意の対象を固定する。 S の任意の元を取ります。 Lean：`intro x hx`\n5. 得られた証明を現在の結論に適用する。 Nat.find の最小性を使います。 Lean：`exact Nat.find_min' hS hx`"
