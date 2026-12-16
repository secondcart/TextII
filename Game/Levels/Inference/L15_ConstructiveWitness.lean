import Game.Topics.Inference

World "Inference"
Level 15
Title "具体的な証人を与える存在証明"

Introduction "
構成的な存在証明では条件を満たす具体的な対象を示します。整数の中から x+1=3 を満たす候補を自分で選び、その候補を検証します。
"

/-- 具体的な証人を与える存在証明。 -/
Statement : ∃ x : ℤ, x + 1 = 3 := by
  Hint (strict := true) "1 を足して 3 になる整数を、3 から 1 を引いて探しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨2, ?_⟩`"
  refine ⟨2, ?_⟩
  Hint (strict := true) "見つけた整数をもとの式に代入し、等号を計算で確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
2 は整数で、2 + 1 = 3 です。この一つの代入例で存在が確かめられます。等式を解いて候補を探す作業と、候補が正しいと確認する作業に分けられます。
"
