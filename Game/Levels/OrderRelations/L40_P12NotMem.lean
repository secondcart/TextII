import Game.Topics.OrderRelations

World "OrderRelations"
Level 40
Title "演習12.5-C準備：12は集合に属さない"

Introduction "上限12は元の集合の元ではありません。"

/-- 演習12.5-C準備：12は集合に属さない。表示された命題を証明してください。 -/
Statement : TextII.p12 ∉ TextII.B46 := by
  Hint "12 が B46 に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "12 が 4 または 6 に等しいことになります。"
  Hint (hidden := true) "入力例：`change TextII.p12 = TextII.p4 ∨ TextII.p12 = TextII.p6 at h`。変数名は画面に合わせてください。"
  change TextII.p12 = TextII.p4 ∨ TextII.p12 = TextII.p6 at h
  Hint "二つの場合に分けます。"
  Hint (hidden := true) "入力例：`rcases h with heq | heq`。変数名は画面に合わせてください。"
  rcases h with heq | heq
  Hint (strict := true) "部分型の等号から自然数の値の等号を得ます。"
  Hint (hidden := true) "入力例：`have hn : (12 : ℕ) = 4 := congrArg Subtype.val heq`。変数名は画面に合わせてください。"
  have hn : (12 : ℕ) = 4 := congrArg Subtype.val heq
  Hint "12 と 4 は異なります。"
  Hint (hidden := true) "入力例：`norm_num at hn`。変数名は画面に合わせてください。"
  norm_num at hn
  Hint (strict := true) "同じ方法で自然数の値の等号を得ます。"
  Hint (hidden := true) "入力例：`have hn : (12 : ℕ) = 6 := congrArg Subtype.val heq`。変数名は画面に合わせてください。"
  have hn : (12 : ℕ) = 6 := congrArg Subtype.val heq
  Hint "12 と 6 は異なります。"
  Hint (hidden := true) "入力例：`norm_num at hn`。変数名は画面に合わせてください。"
  norm_num at hn

NewTheorem TextII.sup46

Conclusion "上限が存在しても最大元とは限りません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 12 が B46 に属すると仮定します。 Lean：`intro h`\n2. 定義上等しい具体的な式に読み替える。 12 が 4 または 6 に等しいことになります。 Lean：`change TextII.p12 = TextII.p4 ∨ TextII.p12 = TextII.p6 at h`\n3. 仮定を分解し、必要な証人や条件を取り出す。 二つの場合に分けます。 Lean：`rcases h with heq | heq`\n4. 後で利用する中間結果を証明する。 部分型の等号から自然数の値の等号を得ます。 Lean：`have hn : (12 : ℕ) = 4 := congrArg Subtype.val heq`\n5. 具体的な数値を計算する。 12 と 4 は異なります。 Lean：`norm_num at hn`\n6. 後で利用する中間結果を証明する。 同じ方法で自然数の値の等号を得ます。 Lean：`have hn : (12 : ℕ) = 6 := congrArg Subtype.val heq`\n7. 具体的な数値を計算する。 12 と 6 は異なります。 Lean：`norm_num at hn`"
