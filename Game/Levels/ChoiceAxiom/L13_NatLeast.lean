import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 13
Title "自然数の非空部分集合には最小元がある"

Introduction "HasLeastMembers は最小元の存在だけを表します。整列順序には全順序も必要です。自然数の通常の順序は全順序であり、この条件も満たします。Lean の classical の依存性と ZF 上の証明可能性は区別します。"

/-- 自然数の非空部分集合には最小元がある。 -/
Statement : TextII.HasLeastMembers (fun a b : ℕ => a ≤ b) := by
  Hint "任意の集合への所属の決定可能性を古典的に用意します。"
  classical
  Hint "非空部分集合 S を取ります。"
  intro S hS
  Hint "条件を満たす最小の自然数とその所属を指定します。"
  refine ⟨Nat.find hS, Nat.find_spec hS, ?_⟩
  Hint "S の任意の元を取ります。"
  intro x hx
  Hint "Nat.find の最小性を使います。"
  exact Nat.find_min' hS hx

NewDefinition TextII.HasLeastMembers
NewTheorem TextII.finiteChoice

Conclusion "自然数の非空部分集合には最小元があるを証明できました。"
