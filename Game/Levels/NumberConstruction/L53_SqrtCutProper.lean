import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 53
Title "√2 の切断に属さない有理数"

Introduction "
第52問の集合に入らない有理数を一つ探します。所属の二つの条件を両方とも満たさない数はどこにありますか。
"

/-- √2 の切断に属さない有理数。 -/
Statement : ∃ x : ℚ, x ∉ TextII.sqrtCut := by
  Hint "正の整数の中で、平方が 2 より大きいものを探します。"
  Hint (hidden := true) "入力例　`refine ⟨2, ?_⟩`"
  refine ⟨2, ?_⟩
  Hint "この数について、所属の否定の内側を二つの不等式に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.mem_sqrtCut]`"
  rw [TextII.mem_sqrtCut]
  Hint "左右の不等式を計算し、どちらも成立しないことを確認します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.sqrtCutNonempty

Conclusion "
### 証明を振り返る
例えば 2 は正で、平方は 4 です。非正でも平方が 2 未満でもないので、この集合は有理数全体とは異なります。
"
