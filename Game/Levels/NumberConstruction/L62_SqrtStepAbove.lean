import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 62
Title "平方が2より大きいときの更新式"

Introduction "平方が2より大きいときの更新式。定義と既習の定理を一つずつ使いましょう。"

/-- 平方が2より大きいときの更新式。 -/
Statement (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : 0 < TextII.sqrtStep s ∧ TextII.sqrtStep s < s ∧ 2 < (TextII.sqrtStep s) ^ 2 := by
  Hint (strict := true) "正の数の商なので更新式は正です。"
  Hint (hidden := true) "入力例：`have hp : 0 < TextII.sqrtStep s := by unfold TextII.sqrtStep; positivity`。変数名は画面に合わせてください。"
  have hp : 0 < TextII.sqrtStep s := by unfold TextII.sqrtStep; positivity
  Hint (strict := true) "差の公式です。"
  Hint (hidden := true) "入力例：`have hd := TextII.sqrtStepDiff s hs`。変数名は画面に合わせてください。"
  have hd := TextII.sqrtStepDiff s hs
  Hint (strict := true) "差の右辺は負です。"
  Hint (hidden := true) "入力例：`have hn : (2 - s ^ 2) / (s + 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)`。変数名は画面に合わせてください。"
  have hn : (2 - s ^ 2) / (s + 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  Hint (strict := true) "平方の差の公式です。"
  Hint (hidden := true) "入力例：`have he := TextII.sqrtStepSquare s hs`。変数名は画面に合わせてください。"
  have he := TextII.sqrtStepSquare s hs
  Hint (strict := true) "平方の差は正です。"
  Hint (hidden := true) "入力例：`have hpos : 0 < 2 * (s ^ 2 - 2) / (s + 2) ^ 2 := div_pos (by linarith) (by positivity)`。変数名は画面に合わせてください。"
  have hpos : 0 < 2 * (s ^ 2 - 2) / (s + 2) ^ 2 := div_pos (by linarith) (by positivity)
  Hint "三つの条件をまとめます。"
  Hint (hidden := true) "入力例：`exact ⟨hp, by linarith, by linarith⟩`。変数名は画面に合わせてください。"
  exact ⟨hp, by linarith, by linarith⟩

NewTheorem TextII.sqrtCutUpper

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 正の数の商なので更新式は正です。 Lean：`have hp : 0 < TextII.sqrtStep s := by unfold TextII.sqrtStep; positivity`\n2. 後で利用する中間結果を証明する。 差の公式です。 Lean：`have hd := TextII.sqrtStepDiff s hs`\n3. 後で利用する中間結果を証明する。 差の右辺は負です。 Lean：`have hn : (2 - s ^ 2) / (s + 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)`\n4. 後で利用する中間結果を証明する。 平方の差の公式です。 Lean：`have he := TextII.sqrtStepSquare s hs`\n5. 後で利用する中間結果を証明する。 平方の差は正です。 Lean：`have hpos : 0 < 2 * (s ^ 2 - 2) / (s + 2) ^ 2 := div_pos (by linarith) (by positivity)`\n6. 得られた証明を現在の結論に適用する。 三つの条件をまとめます。 Lean：`exact ⟨hp, by linarith, by linarith⟩`"
