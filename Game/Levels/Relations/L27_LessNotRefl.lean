import Game.Topics.Relations

World "Relations"
Level 27
Title "補充演習：厳密な大小関係は反射的でない"

Introduction "反射性を否定するには、自分自身と関係にない元を一つ選べば十分です。"

/-- 補充演習：厳密な大小関係は反射的でない。表示された命題を証明してください。 -/
Statement : ¬ TextII.RelRefl TextII.lessRel := by
  Hint "反射性が成立すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "全称命題の形に展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelRefl at h`。変数名は画面に合わせてください。"
  unfold TextII.RelRefl at h
  Hint (strict := true) "具体的な整数 0 に適用します。"
  Hint (hidden := true) "入力例：`have h0 : TextII.lessRel 0 0 := h 0`。変数名は画面に合わせてください。"
  have h0 : TextII.lessRel 0 0 := h 0
  Hint "関係の定義を展開します。"
  Hint (hidden := true) "入力例：`change (0 : ℤ) < 0 at h0`。変数名は画面に合わせてください。"
  change (0 : ℤ) < 0 at h0
  Hint "0 < 0 は矛盾です。"
  Hint (hidden := true) "入力例：`norm_num at h0`。変数名は画面に合わせてください。"
  norm_num at h0

NewTheorem TextII.evenDiffTrans

Conclusion "0 < 0 は偽です。すべての元について反例を示す必要はありません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 反射性が成立すると仮定します。 Lean：`intro h`\n2. 定義を展開する。 全称命題の形に展開します。 Lean：`unfold TextII.RelRefl at h`\n3. 後で利用する中間結果を証明する。 具体的な整数 0 に適用します。 Lean：`have h0 : TextII.lessRel 0 0 := h 0`\n4. 定義上等しい具体的な式に読み替える。 関係の定義を展開します。 Lean：`change (0 : ℤ) < 0 at h0`\n5. 具体的な数値を計算する。 0 < 0 は矛盾です。 Lean：`norm_num at h0`"
