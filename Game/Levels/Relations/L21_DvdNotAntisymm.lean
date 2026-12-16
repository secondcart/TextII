import Game.Topics.Relations

World "Relations"
Level 21
Title "整数の整除関係：反対称性の反例"

Introduction "
1 と -1 は互いに割り切りますが、等しくありません。正の自然数上の場合と区別してください。
"

/-- 整数の整除関係：反対称性の反例。 -/
Statement : ¬ TextII.RelAntisymm TextII.dvdRel := by
  Hint (strict := true) "反対称性が成立すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "反対称性の定義を {h} で展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelAntisymm at {h}`"
  unfold TextII.RelAntisymm at h
  Hint (strict := true) "-1 = 1*(-1) を証人 -1 で示します。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : TextII.dvdRel 1 (-1) := ⟨-1, rfl⟩`"
  have h1 : TextII.dvdRel 1 (-1) := ⟨-1, rfl⟩
  Hint (strict := true) "1 = (-1)*(-1) を証人 -1 で示します。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : TextII.dvdRel (-1) 1 := ⟨-1, rfl⟩`"
  have h2 : TextII.dvdRel (-1) 1 := ⟨-1, rfl⟩
  Hint (strict := true) "反対称性 {h} に二つの整数と両方向の関係を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : (1 : ℤ) = -1 := {h} 1 (-1) {h1} {h2}`"
  have hbad : (1 : ℤ) = -1 := h 1 (-1) h1 h2
  Hint (strict := true) "1 = -1 は矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {hbad}`"
  norm_num at hbad

NewTheorem TextII.dvdRelNotSymm

Conclusion "
### 証明を振り返る
1 と −1 は互いに相手の −1 倍ですが、等しくありません。符号の違いを許す整数上では整除の反対称性が破れます。
"
