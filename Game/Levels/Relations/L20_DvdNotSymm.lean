import Game.Topics.Relations

World "Relations"
Level 20
Title "整数の整除関係：対称性の反例"

Introduction "1 は 2 を割り切りますが、2 は 1 を割り切りません。"

/-- 整数の整除関係：対称性の反例。表示された命題を証明してください。 -/
Statement : ¬ TextII.RelSymm TextII.dvdRel := by
  Hint "整除関係が対称的だと仮定します。"
  intro h
  Hint "h を全称命題に展開します。"
  unfold TextII.RelSymm at h
  Hint "2 = 1*2 なので `have h12 : TextII.dvdRel 1 2 := ⟨2, rfl⟩` と書けます。"
  have h12 : TextII.dvdRel 1 2 := ⟨2, rfl⟩
  Hint "h に具体的な整数 1,2 と h12 を渡します。"
  have h21 : TextII.dvdRel 2 1 := h 1 2 h12
  Hint "1 = 2*k を満たす整数 k を取り出します。"
  rcases h21 with ⟨k, hk⟩
  Hint "1 が 2 の整数倍になることはないので矛盾です。"
  omega

NewTheorem TextII.dvdRelTrans

Conclusion "整除関係は整数上では対称的ではありません。"
