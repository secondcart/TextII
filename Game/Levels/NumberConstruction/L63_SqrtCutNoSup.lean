import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 63
Title "発展：有理数には上限が存在しない"

Introduction "平方が2の有理数はないという既習の結果は hNoSquare として明示します。実数の存在や平方根は使用しません。"

/-- 発展：有理数には上限が存在しない。 -/
Statement (hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2) : ¬ ∃ s : ℚ, IsLUB TextII.sqrtCut s := by
  Hint "上限が存在すると仮定します。"
  intro h
  Hint "上限とその性質を取り出します。"
  rcases h with ⟨s, hs⟩
  Hint "1は切断に属します。"
  have h1 : (1 : ℚ) ∈ TextII.sqrtCut := by change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2; norm_num
  Hint "上限は上界なので1以上です。"
  have hle : (1 : ℚ) ≤ s := hs.1 h1
  Hint "したがって正です。"
  have hp : 0 < s := by linarith
  Hint "平方が2未満かどうかで分けます。"
  by_cases hlt : s ^ 2 < 2
  Hint "第一の場合は上限より大きい切断の元が得られます。"
  have hm : TextII.sqrtStep s ∈ TextII.sqrtCut := Or.inr (TextII.sqrtStepBelow s hp hlt)
  Hint "上界の条件に矛盾します。"
  exact (not_lt_of_ge (hs.1 hm)) (TextII.sqrtStepLarger s hp hlt)
  Hint "平方が2と等しい場合は仮定で除外されます。"
  have hgt : 2 < s ^ 2 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (hNoSquare s))
  Hint "更新式の三つの性質を得ます。"
  rcases TextII.sqrtStepAbove s hp hgt with ⟨hp', hlt', hsq'⟩
  Hint "更新式も上界です。"
  have hub : TextII.sqrtStep s ∈ upperBounds TextII.sqrtCut := TextII.sqrtCutUpper _ hp' hsq'
  Hint "上限は全ての上界以下であることに矛盾します。"
  exact (not_lt_of_ge (hs.2 hub)) hlt'

NewDefinition IsLUB
NewTheorem TextII.sqrtStepAbove

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
