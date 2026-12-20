import Game.Topics.Relations

World "Relations"
Level 20
Title "整数の整除関係：対称性の反例"

Introduction "
整除関係が対称なら、割る数と割られる数をいつでも交換できるはずです。その主張を否定するには、どんな組を選べばよいでしょうか。
"

/-- 整数の整除関係：対称性の反例。 -/
Statement : ¬ TextII.RelSymm TextII.dvdRel := by
  Hint "整除関係が対称的だと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "{h} を全称命題に展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.RelSymm at {h}`"
  unfold TextII.RelSymm at h
  Hint (strict := true) "一方向にだけ割り切れる組を選べますか。まず成り立つ向きの倍率を与えましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h12 : TextII.dvdRel 1 2 := ⟨2, rfl⟩`"
  have h12 : TextII.dvdRel 1 2 := ⟨2, rfl⟩
  Hint (strict := true) "対称性 {h} を選んだ組に使うと、どちらがどちらを割り切ることになりますか。"
  Hint (hidden := true) (strict := true) "入力例　`have h21 : TextII.dvdRel 2 1 := {h} 1 2 {h12}`"
  have h21 : TextII.dvdRel 2 1 := h 1 2 h12
  Hint "逆向きの整除から、整数の倍率とそれが満たす等式を取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {h21} with ⟨k, hk⟩`"
  rcases h21 with ⟨k, hk⟩
  Hint "その等式を満たす整数があるか、整数の計算で確かめましょう。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.dvdRelTrans

Conclusion "
### 証明を振り返る
1 は 2 を割り切りますが、2 は 1 を割り切りません。整除関係では、約数と倍数の役割を自由には交換できません。
"
