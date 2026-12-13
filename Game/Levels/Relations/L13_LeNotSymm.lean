import Game.Topics.Relations

World "Relations"
Level 13
Title "自然数の順序：対称性の反例"

Introduction "1 ≤ 2 は真ですが、2 ≤ 1 は偽です。対称性を仮定すると矛盾することを示します。"

/-- 自然数の順序：対称性の反例。表示された命題を証明してください。 -/
Statement : ¬ TextII.RelSymm TextII.leRel := by
  Hint "対称性が成立すると仮定します。"
  intro h
  Hint "h を任意の a,b に関する含意に展開します。"
  unfold TextII.RelSymm at h
  Hint "`have h12 : TextII.leRel 1 2 := Nat.le_succ 1` で 1 ≤ 2 を得ます。"
  have h12 : TextII.leRel 1 2 := Nat.le_succ 1
  Hint "h に 1,2 と h12 を渡し、逆向きの関係を得ます。"
  have h21 : TextII.leRel 2 1 := h 1 2 h12
  Hint "h21 を不等式に変換します。"
  change (2 : ℕ) ≤ 1 at h21
  Hint "2 ≤ 1 は矛盾です。"
  norm_num at h21

NewTheorem Nat.le_succ

Conclusion "対称性を否定するには一組の反例で十分です。"
