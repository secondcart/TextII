import Game.Topics.Relations

World "Relations"
Level 13
Title "自然数の順序：対称性の反例"

Introduction "1 ≤ 2 は真ですが、2 ≤ 1 は偽です。対称性を仮定すると矛盾することを示します。"

/-- 自然数の順序：対称性の反例。表示された命題を証明してください。 -/
Statement : ¬ TextII.RelSymm TextII.leRel := by
  Hint "対称性が成立すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "h を任意の a,b に関する含意に展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelSymm at h`。変数名は画面に合わせてください。"
  unfold TextII.RelSymm at h
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have h12 : TextII.leRel 1 2 := Nat.le_succ 1` で 1 ≤ 2 を得ます。"
  have h12 : TextII.leRel 1 2 := Nat.le_succ 1
  Hint (strict := true) "h に 1,2 と h12 を渡し、逆向きの関係を得ます。"
  Hint (hidden := true) "入力例：`have h21 : TextII.leRel 2 1 := h 1 2 h12`。変数名は画面に合わせてください。"
  have h21 : TextII.leRel 2 1 := h 1 2 h12
  Hint "h21 を不等式に変換します。"
  Hint (hidden := true) "入力例：`change (2 : ℕ) ≤ 1 at h21`。変数名は画面に合わせてください。"
  change (2 : ℕ) ≤ 1 at h21
  Hint "2 ≤ 1 は矛盾です。"
  Hint (hidden := true) "入力例：`norm_num at h21`。変数名は画面に合わせてください。"
  norm_num at h21

NewTheorem Nat.le_succ

Conclusion "対称性を否定するには一組の反例で十分です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 対称性が成立すると仮定します。 Lean：`intro h`\n2. 定義を展開する。 h を任意の a,b に関する含意に展開します。 Lean：`unfold TextII.RelSymm at h`\n3. 後で利用する中間結果を証明する。 Lean：`have h12 : TextII.leRel 1 2 := Nat.le_succ 1`\n4. 後で利用する中間結果を証明する。 h に 1,2 と h12 を渡し、逆向きの関係を得ます。 Lean：`have h21 : TextII.leRel 2 1 := h 1 2 h12`\n5. 定義上等しい具体的な式に読み替える。 h21 を不等式に変換します。 Lean：`change (2 : ℕ) ≤ 1 at h21`\n6. 具体的な数値を計算する。 2 ≤ 1 は矛盾です。 Lean：`norm_num at h21`"
