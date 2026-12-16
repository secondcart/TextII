import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 18
Title "演習24.3(2)-A：整数の通常の順序は整列順序でない"

Introduction "演習24.3(2)-A：整数の通常の順序は整列順序でない。仮定と証明目標を確認しましょう。"

/-- 演習24.3(2)-A：整数の通常の順序は整列順序でない。 -/
Statement : ¬ TextII.HasLeastMembers (fun a b : ℤ => a ≤ b) := by
  Hint "最小元の存在条件を仮定します。"
  Hint (hidden := true) "入力例：`intro hw`。変数名は画面に合わせてください。"
  intro hw
  Hint "整数全体が非空なので最小元 m を得ます。"
  Hint (hidden := true) "入力例：`rcases hw (Set.univ : Set ℤ) ⟨0, Set.mem_univ 0⟩ with ⟨m, hm, hmin⟩`。変数名は画面に合わせてください。"
  rcases hw (Set.univ : Set ℤ) ⟨0, Set.mem_univ 0⟩ with ⟨m, hm, hmin⟩
  Hint (strict := true) "m-1 も整数なので最小性を適用します。"
  Hint (hidden := true) "入力例：`have hle : m ≤ m - 1 := hmin (m - 1) (Set.mem_univ (m - 1))`。変数名は画面に合わせてください。"
  have hle : m ≤ m - 1 := hmin (m - 1) (Set.mem_univ (m - 1))
  Hint "m 以下でないはずの m-1 への不等式が矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.adjacentInj

Conclusion "演習24.3(2)-A：整数の通常の順序は整列順序でないを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 最小元の存在条件を仮定します。 Lean：`intro hw`\n2. 仮定を分解し、必要な証人や条件を取り出す。 整数全体が非空なので最小元 m を得ます。 Lean：`rcases hw (Set.univ : Set ℤ) ⟨0, Set.mem_univ 0⟩ with ⟨m, hm, hmin⟩`\n3. 後で利用する中間結果を証明する。 m-1 も整数なので最小性を適用します。 Lean：`have hle : m ≤ m - 1 := hmin (m - 1) (Set.mem_univ (m - 1))`\n4. 整数・自然数の線形算術を確認する。 m 以下でないはずの m-1 への不等式が矛盾します。 Lean：`omega`"
