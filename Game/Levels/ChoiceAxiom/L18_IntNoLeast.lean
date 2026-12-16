import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 18
Title "整数の通常の順序は整列順序でない"

Introduction "
整列順序では空でないどの部分集合にも最小元があります。この条件を否定するには、どの候補よりもさらに小さい元を取れる部分集合を一つ探しましょう。

整数全体が非空なので最小元 m を得ます。
"

/-- 整数の通常の順序は整列順序でない。 -/
Statement : ¬ TextII.HasLeastMembers (fun a b : ℤ => a ≤ b) := by
  Hint (strict := true) "最小元の存在条件を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hw`"
  intro hw
  Hint (strict := true) "整数全体が非空なので最小元 m を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hw} (Set.univ : Set ℤ) ⟨0, Set.mem_univ 0⟩ with ⟨m, hm, hmin⟩`"
  rcases hw (Set.univ : Set ℤ) ⟨0, Set.mem_univ 0⟩ with ⟨m, hm, hmin⟩
  Hint (strict := true) "{m}-1 も整数なので最小性を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have hle : {m} ≤ {m} - 1 := {hmin} ({m} - 1) (Set.mem_univ ({m} - 1))`"
  have hle : m ≤ m - 1 := hmin (m - 1) (Set.mem_univ (m - 1))
  Hint (strict := true) "{m} 以下でないはずの {m}-1 への不等式が矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.adjacentInj

Conclusion "
### 紙の証明
整数全体は空でない。最小の整数 m が存在すると仮定すれば、m−1 も整数なので m ≤ m−1 が必要になる。これは不可能だから、整数の通常の順序は整列順序ではない。
"
