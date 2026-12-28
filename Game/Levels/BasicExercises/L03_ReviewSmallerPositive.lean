import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 3
Title "より小さい正の実数の存在"

Introduction "
第2問では上に制限がありませんでした。今度は、与えられた正の実数 `ε` と `0` の間に必ず一つ実数を選べますか。
"

/-- より小さい正の実数の存在。 -/
Statement : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 < y ∧ y < ε := by
  Hint "上端と、それが正だという仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro ε hε`"
  intro ε hε
  Hint "上端からも下端からも離れた点を一つ選び、二つの不等式を別々のゴールにしましょう。"
  Hint (hidden := true) "入力例　`refine ⟨{ε} / 2, ?_, ?_⟩`"
  refine ⟨ε / 2, ?_, ?_⟩
  Hint "上端が正であることから、選んだ点が正だと示します。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith
  Hint "同じ仮定から、選んだ点が上端より小さいことを示します。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.reviewRealNoMaximum

Conclusion "
### 紙の証明
`ε > 0` が与えられたら、例えば `ε / 2` を取ります。この数は正で、`ε` から引いた差も `ε / 2 > 0` です。したがって二つの端点の間にあります。
"
