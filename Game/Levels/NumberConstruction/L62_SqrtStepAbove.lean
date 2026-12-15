import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 62
Title "平方が2より大きいときの更新式"

Introduction "平方が2より大きいときの更新式。定義と既習の定理を一つずつ使いましょう。"

/-- 平方が2より大きいときの更新式。 -/
Statement (s : ℚ) (hs : 0 < s) (hsq : 2 < s ^ 2) : 0 < TextII.sqrtStep s ∧ TextII.sqrtStep s < s ∧ 2 < (TextII.sqrtStep s) ^ 2 := by
  Hint "正の数の商なので更新式は正です。"
  have hp : 0 < TextII.sqrtStep s := by unfold TextII.sqrtStep; positivity
  Hint "差の公式です。"
  have hd := TextII.sqrtStepDiff s hs
  Hint "差の右辺は負です。"
  have hn : (2 - s ^ 2) / (s + 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  Hint "平方の差の公式です。"
  have he := TextII.sqrtStepSquare s hs
  Hint "平方の差は正です。"
  have hpos : 0 < 2 * (s ^ 2 - 2) / (s + 2) ^ 2 := div_pos (by linarith) (by positivity)
  Hint "三つの条件をまとめます。"
  exact ⟨hp, by linarith, by linarith⟩

NewTheorem TextII.sqrtCutUpper

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
