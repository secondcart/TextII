import Game.Topics.Relations

World "Relations"
Level 21
Title "整数の整除関係：反対称性の反例"

Introduction "
第20問では一方向だけ整除が成り立つ組を探しました。反対称性を否定するには、両方向に割り切り合うのに等しくない整数が必要です。どんな組があるでしょうか。
"

/-- 整数の整除関係：反対称性の反例。 -/
Statement : ¬ TextII.RelAntisymm TextII.dvdRel := by
  Hint "反対称性が成立すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "反対称性の定義を {h} で展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.RelAntisymm at {h}`"
  unfold TextII.RelAntisymm at h
  Hint (strict := true) "互いに整数倍になる異なる二数を選べますか。まず一方向の整除を示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : TextII.dvdRel 1 (-1) := ⟨-1, rfl⟩`"
  have h1 : TextII.dvdRel 1 (-1) := ⟨-1, rfl⟩
  Hint (strict := true) "同じ組を逆向きに見ると、どんな倍率で整除を示せますか。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : TextII.dvdRel (-1) 1 := ⟨-1, rfl⟩`"
  have h2 : TextII.dvdRel (-1) 1 := ⟨-1, rfl⟩
  Hint (strict := true) "反対称性 {h} に二つの整数と両方向の関係を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : (1 : ℤ) = -1 := {h} 1 (-1) {h1} {h2}`"
  have hbad : (1 : ℤ) = -1 := h 1 (-1) h1 h2
  Hint "得られた等号が偽であることを数値計算で確かめましょう。"
  Hint (hidden := true) "入力例　`norm_num at {hbad}`"
  norm_num at hbad

NewTheorem TextII.dvdRelNotSymm

Conclusion "
### 証明を振り返る
1 と −1 は互いに相手の −1 倍ですが、等しくありません。符号の違いを許す整数上では整除の反対称性が破れます。

### 紙で考える課題
対象を正の整数に限ると、整除関係が反対称になるのはなぜでしょうか。正の整数 a と b が互いに割り切るとき、二つの倍率の符号に注目して説明してください。
"
