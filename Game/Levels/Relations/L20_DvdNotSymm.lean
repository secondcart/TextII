import Game.Topics.Relations

World "Relations"
Level 20
Title "整数の整除関係：対称性の反例"

Introduction "
1 は 2 を割り切りますが、2 は 1 を割り切りません。

途中で `TextII.dvdRel 1 2` が分かると、どの条件に使えるでしょうか。
"

/-- 整数の整除関係：対称性の反例。 -/
Statement : ¬ TextII.RelSymm TextII.dvdRel := by
  Hint (strict := true) "整除関係が対称的だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "{h} を全称命題に展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelSymm at {h}`"
  unfold TextII.RelSymm at h
  Hint (strict := true) "途中で使う `TextII.dvdRel 1 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h12 : TextII.dvdRel 1 2 := ⟨2, rfl⟩`"
  have h12 : TextII.dvdRel 1 2 := ⟨2, rfl⟩
  Hint (strict := true) "{h} に具体的な整数 1,2 と {h12} を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`have h21 : TextII.dvdRel 2 1 := {h} 1 2 {h12}`"
  have h21 : TextII.dvdRel 2 1 := h 1 2 h12
  Hint (strict := true) "1 = 2*k を満たす整数 k を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h21} with ⟨k, hk⟩`"
  rcases h21 with ⟨k, hk⟩
  Hint (strict := true) "1 が 2 の整数倍になることはないので矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.dvdRelTrans

Conclusion "
### 証明を振り返る
1 は 2 を割り切りますが、2 は 1 を割り切りません。整除関係では、約数と倍数の役割を自由には交換できません。
"
