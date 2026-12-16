import Game.Topics.Relations

World "Relations"
Level 20
Title "整数の整除関係：対称性の反例"

Introduction "1 は 2 を割り切りますが、2 は 1 を割り切りません。"

/-- 整数の整除関係：対称性の反例。表示された命題を証明してください。 -/
Statement : ¬ TextII.RelSymm TextII.dvdRel := by
  Hint "整除関係が対称的だと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "h を全称命題に展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelSymm at h`。変数名は画面に合わせてください。"
  unfold TextII.RelSymm at h
  Hint (strict := true) "2 = 1*2 なので  と書けます。"
  Hint (hidden := true) "2 = 1*2 なので `have h12 : TextII.dvdRel 1 2 := ⟨2, rfl⟩` と書けます。"
  have h12 : TextII.dvdRel 1 2 := ⟨2, rfl⟩
  Hint (strict := true) "h に具体的な整数 1,2 と h12 を渡します。"
  Hint (hidden := true) "入力例：`have h21 : TextII.dvdRel 2 1 := h 1 2 h12`。変数名は画面に合わせてください。"
  have h21 : TextII.dvdRel 2 1 := h 1 2 h12
  Hint "1 = 2*k を満たす整数 k を取り出します。"
  Hint (hidden := true) "入力例：`rcases h21 with ⟨k, hk⟩`。変数名は画面に合わせてください。"
  rcases h21 with ⟨k, hk⟩
  Hint "1 が 2 の整数倍になることはないので矛盾です。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.dvdRelTrans

Conclusion "整除関係は整数上では対称的ではありません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 整除関係が対称的だと仮定します。 Lean：`intro h`\n2. 定義を展開する。 h を全称命題に展開します。 Lean：`unfold TextII.RelSymm at h`\n3. 後で利用する中間結果を証明する。 Lean：`have h12 : TextII.dvdRel 1 2 := ⟨2, rfl⟩`\n4. 後で利用する中間結果を証明する。 h に具体的な整数 1,2 と h12 を渡します。 Lean：`have h21 : TextII.dvdRel 2 1 := h 1 2 h12`\n5. 仮定を分解し、必要な証人や条件を取り出す。 1 = 2*k を満たす整数 k を取り出します。 Lean：`rcases h21 with ⟨k, hk⟩`\n6. 整数・自然数の線形算術を確認する。 1 が 2 の整数倍になることはないので矛盾です。 Lean：`omega`"
