import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 18
Title "演習24.3(2)-A：整数の通常の順序は整列順序でない"

Introduction "演習24.3(2)-A：整数の通常の順序は整列順序でない。仮定と証明目標を確認しましょう。"

/-- 演習24.3(2)-A：整数の通常の順序は整列順序でない。 -/
Statement : ¬ TextII.HasLeastMembers (fun a b : ℤ => a ≤ b) := by
  Hint "最小元の存在条件を仮定します。"
  intro hw
  Hint "整数全体が非空なので最小元 m を得ます。"
  rcases hw (Set.univ : Set ℤ) ⟨0, Set.mem_univ 0⟩ with ⟨m, hm, hmin⟩
  Hint "m-1 も整数なので最小性を適用します。"
  have hle : m ≤ m - 1 := hmin (m - 1) (Set.mem_univ (m - 1))
  Hint "m 以下でないはずの m-1 への不等式が矛盾します。"
  omega

NewTheorem TextII.adjacentInj

Conclusion "演習24.3(2)-A：整数の通常の順序は整列順序でないを証明できました。"
