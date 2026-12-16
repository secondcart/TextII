import Game.Topics.Relations

World "Relations"
Level 25
Title "演習10.2(3)：反対称性の反例"

Introduction "0 と 2 は異なりますが差はどちら向きも偶数です。"

/-- 演習10.2(3)：反対称性の反例。表示された命題を証明してください。 -/
Statement : ¬ TextII.RelAntisymm TextII.evenDiff := by
  Hint "反対称性を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "h の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelAntisymm at h`。変数名は画面に合わせてください。"
  unfold TextII.RelAntisymm at h
  Hint (strict := true) "0-2 = 2*(-1) なので  と書けます。"
  Hint (hidden := true) "0-2 = 2*(-1) なので `have h02 : TextII.evenDiff 0 2 := ⟨-1, rfl⟩` と書けます。"
  have h02 : TextII.evenDiff 0 2 := ⟨-1, rfl⟩
  Hint (strict := true) "2-0 = 2*1 なので  と書けます。"
  Hint (hidden := true) "2-0 = 2*1 なので `have h20 : TextII.evenDiff 2 0 := ⟨1, rfl⟩` と書けます。"
  have h20 : TextII.evenDiff 2 0 := ⟨1, rfl⟩
  Hint (strict := true) "反対称性 h に二つの関係を渡すと 0 = 2 が得られます。"
  Hint (hidden := true) "入力例：`have hbad : (0 : ℤ) = 2 := h 0 2 h02 h20`。変数名は画面に合わせてください。"
  have hbad : (0 : ℤ) = 2 := h 0 2 h02 h20
  Hint "0 = 2 は矛盾です。"
  Hint (hidden := true) "入力例：`norm_num at hbad`。変数名は画面に合わせてください。"
  norm_num at hbad

NewTheorem TextII.evenDiffSymm

Conclusion "反対称性は成立しません。対称性が成立することとは矛盾しません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 反対称性を仮定します。 Lean：`intro h`\n2. 定義を展開する。 h の定義を展開します。 Lean：`unfold TextII.RelAntisymm at h`\n3. 後で利用する中間結果を証明する。 Lean：`have h02 : TextII.evenDiff 0 2 := ⟨-1, rfl⟩`\n4. 後で利用する中間結果を証明する。 Lean：`have h20 : TextII.evenDiff 2 0 := ⟨1, rfl⟩`\n5. 後で利用する中間結果を証明する。 反対称性 h に二つの関係を渡すと 0 = 2 が得られます。 Lean：`have hbad : (0 : ℤ) = 2 := h 0 2 h02 h20`\n6. 具体的な数値を計算する。 0 = 2 は矛盾です。 Lean：`norm_num at hbad`"
