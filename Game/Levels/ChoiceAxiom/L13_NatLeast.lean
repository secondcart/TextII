import Game.Topics.ChoiceAxiom

open Set
open scoped Classical

World "ChoiceAxiom"
Level 13
Title "自然数の非空部分集合には最小元がある"

Introduction "
HasLeastMembers は最小元の存在だけを表します。整列順序には全順序も必要です。自然数の通常の順序は全順序であり、この条件も満たします。Lean の classical の依存性と ZF 上の証明可能性は区別します。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 自然数の非空部分集合には最小元がある。 -/
Statement : TextII.HasLeastMembers (fun a b : ℕ => a ≤ b) := by
  Hint (strict := true) "非空部分集合 S を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro S hS`"
  intro S hS
  Hint (strict := true) "条件を満たす最小の自然数とその所属を指定します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨Nat.find {hS}, Nat.find_spec {hS}, ?_⟩`"
  refine ⟨Nat.find hS, Nat.find_spec hS, ?_⟩
  Hint (strict := true) "{S} の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "Nat.find の最小性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact Nat.find_min' {hS} {hx}`"
  exact Nat.find_min' hS hx

NewDefinition TextII.HasLeastMembers
NewTheorem TextII.finiteChoice

Conclusion "
### 証明を振り返る
自然数の非空部分集合には最小元が存在します。複数の候補があっても、最小という条件で選ぶ元を一意に決められます。
"
