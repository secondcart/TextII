import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 22
Title "演習24.3(2)-C：閉区間の通常の順序は整列順序でない"

Introduction "第18ワールドの ClosedInterval を再利用します。閉区間全体の最小元0の存在だけでは整列順序とはいえません。"

/-- 演習24.3(2)-C：閉区間の通常の順序は整列順序でない。 -/
Statement : ¬ TextII.HasLeastMembers (fun a b : TextII.ClosedInterval => a.val ≤ b.val) := by
  Hint "閉区間の全ての非空部分集合に最小元があると仮定します。"
  Hint (hidden := true) "入力例：`intro hw`。変数名は画面に合わせてください。"
  intro hw
  Hint (strict := true) "1 は閉区間に属します。"
  Hint (hidden := true) "入力例：`have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩`。変数名は画面に合わせてください。"
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  Hint (strict := true) "正の元だけを集めた部分集合は非空です。"
  Hint (hidden := true) "入力例：`have hne : (\\{x : TextII.ClosedInterval | 0 < x.val} : Set TextII.ClosedInterval).Nonempty := ⟨⟨1, h1⟩, (show (0 : ℝ) < 1 from by norm_num)⟩`。変数名は画面に合わせてください。"
  have hne : ({x : TextII.ClosedInterval | 0 < x.val} : Set TextII.ClosedInterval).Nonempty := ⟨⟨1, h1⟩, (show (0 : ℝ) < 1 from by norm_num)⟩
  Hint "この部分集合の最小元を取ります。"
  Hint (hidden := true) "入力例：`rcases hw _ hne with ⟨m, hm, hmin⟩`。変数名は画面に合わせてください。"
  rcases hw _ hne with ⟨m, hm, hmin⟩
  Hint "最小元が正であることを明示します。"
  Hint (hidden := true) "入力例：`change 0 < m.val at hm`。変数名は画面に合わせてください。"
  change 0 < m.val at hm
  Hint (strict := true) "半分の値も閉区間に入ります。"
  Hint (hidden := true) "入力例：`have hhalf : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := TextII.unitIntervalHalfMem m hm`。変数名は画面に合わせてください。"
  have hhalf : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := TextII.unitIntervalHalfMem m hm
  Hint (strict := true) "半分の値は正です。"
  Hint (hidden := true) "入力例：`have hpos : (0 : ℝ) < m.val / 2 := by linarith`。変数名は画面に合わせてください。"
  have hpos : (0 : ℝ) < m.val / 2 := by linarith
  Hint (strict := true) "最小性を正の半分の元に適用します。"
  Hint (hidden := true) "入力例：`have hle : m.val ≤ m.val / 2 := hmin ⟨m.val / 2, hhalf⟩ hpos`。変数名は画面に合わせてください。"
  have hle : m.val ≤ m.val / 2 := hmin ⟨m.val / 2, hhalf⟩ hpos
  Hint "元の正値性と矛盾します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem TextII.unitIntervalHalfMem

Conclusion "演習24.3(2)-C：閉区間の通常の順序は整列順序でないを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 閉区間の全ての非空部分集合に最小元があると仮定します。 Lean：`intro hw`\n2. 後で利用する中間結果を証明する。 1 は閉区間に属します。 Lean：`have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩`\n3. 後で利用する中間結果を証明する。 正の元だけを集めた部分集合は非空です。 Lean：`have hne : ({x : TextII.ClosedInterval | 0 < x.val} : Set TextII.ClosedInterval).Nonempty := ⟨⟨1, h1⟩, (show (0 : ℝ) < 1 from by norm_num)⟩`\n4. 仮定を分解し、必要な証人や条件を取り出す。 この部分集合の最小元を取ります。 Lean：`rcases hw _ hne with ⟨m, hm, hmin⟩`\n5. 定義上等しい具体的な式に読み替える。 最小元が正であることを明示します。 Lean：`change 0 < m.val at hm`\n6. 後で利用する中間結果を証明する。 半分の値も閉区間に入ります。 Lean：`have hhalf : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := TextII.unitIntervalHalfMem m hm`\n7. 後で利用する中間結果を証明する。 半分の値は正です。 Lean：`have hpos : (0 : ℝ) < m.val / 2 := by linarith`\n8. 後で利用する中間結果を証明する。 最小性を正の半分の元に適用します。 Lean：`have hle : m.val ≤ m.val / 2 := hmin ⟨m.val / 2, hhalf⟩ hpos`\n9. 線形の等式・不等式から結論を導く。 元の正値性と矛盾します。 Lean：`linarith`"
