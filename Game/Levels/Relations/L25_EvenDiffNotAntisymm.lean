import Game.Topics.Relations

World "Relations"
Level 25
Title "演習10.2(3)：反対称性の反例"

Introduction "0 と 2 は異なりますが差はどちら向きも偶数です。"

/-- 演習10.2(3)：反対称性の反例。表示された命題を証明してください。 -/
Statement : ¬ TextII.RelAntisymm TextII.evenDiff := by
  Hint "反対称性を仮定します。"
  intro h
  Hint "h の定義を展開します。"
  unfold TextII.RelAntisymm at h
  Hint "0-2 = 2*(-1) なので `have h02 : TextII.evenDiff 0 2 := ⟨-1, rfl⟩` と書けます。"
  have h02 : TextII.evenDiff 0 2 := ⟨-1, rfl⟩
  Hint "2-0 = 2*1 なので `have h20 : TextII.evenDiff 2 0 := ⟨1, rfl⟩` と書けます。"
  have h20 : TextII.evenDiff 2 0 := ⟨1, rfl⟩
  Hint "反対称性 h に二つの関係を渡すと 0 = 2 が得られます。"
  have hbad : (0 : ℤ) = 2 := h 0 2 h02 h20
  Hint "0 = 2 は矛盾です。"
  norm_num at hbad

NewTheorem TextII.evenDiffSymm

Conclusion "反対称性は成立しません。対称性が成立することとは矛盾しません。"
