import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 22
Title "演習24.3(2)-C：閉区間の通常の順序は整列順序でない"

Introduction "第18ワールドの ClosedInterval を再利用します。閉区間全体の最小元0の存在だけでは整列順序とはいえません。"

/-- 演習24.3(2)-C：閉区間の通常の順序は整列順序でない。 -/
Statement : ¬ TextII.HasLeastMembers (fun a b : TextII.ClosedInterval => a.val ≤ b.val) := by
  Hint "閉区間の全ての非空部分集合に最小元があると仮定します。"
  intro hw
  Hint "1 は閉区間に属します。"
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  Hint "正の元だけを集めた部分集合は非空です。"
  have hne : ({x : TextII.ClosedInterval | 0 < x.val} : Set TextII.ClosedInterval).Nonempty := ⟨⟨1, h1⟩, (show (0 : ℝ) < 1 from by norm_num)⟩
  Hint "この部分集合の最小元を取ります。"
  rcases hw _ hne with ⟨m, hm, hmin⟩
  Hint "最小元が正であることを明示します。"
  change 0 < m.val at hm
  Hint "半分の値も閉区間に入ります。"
  have hhalf : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := TextII.unitIntervalHalfMem m hm
  Hint "半分の値は正です。"
  have hpos : (0 : ℝ) < m.val / 2 := by linarith
  Hint "最小性を正の半分の元に適用します。"
  have hle : m.val ≤ m.val / 2 := hmin ⟨m.val / 2, hhalf⟩ hpos
  Hint "元の正値性と矛盾します。"
  linarith

NewTheorem TextII.unitIntervalHalfMem

Conclusion "演習24.3(2)-C：閉区間の通常の順序は整列順序でないを証明できました。"
