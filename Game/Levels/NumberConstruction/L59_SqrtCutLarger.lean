import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 59
Title "√2 の切断には最大元がない"

Introduction "
第57・58問の更新式は、正の元に使えます。切断の元が 0 以下のときは、どのようにしてそれより大きな元を探せばよいでしょうか。
"

/-- √2 の切断には最大元がない。 -/
Statement : ∀ q ∈ TextII.sqrtCut, ∃ r ∈ TextII.sqrtCut, q < r := by
  Hint "任意の有理数と、それが切断に入るという仮定を取ります。"
  Hint (hidden := true) "入力例　`intro q hq`"
  intro q hq
  Hint "所属を、符号と平方についての選言に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.mem_sqrtCut] at {hq}`"
  rw [TextII.mem_sqrtCut] at hq
  Hint (strict := true) "もとの値が非正かどうかで、使う方法を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases h : {q} ≤ 0`"
  by_cases h : q ≤ 0
  Hint "非正の元より大きく、平方が 2 未満の正の有理数を一つ挙げられますか。"
  Hint (hidden := true) "入力例　`refine ⟨1, ?_, ?_⟩`"
  refine ⟨1, ?_, ?_⟩
  Hint "選んだ数について切断の所属条件を開きます。"
  Hint (hidden := true) "入力例　`rw [TextII.mem_sqrtCut]`"
  rw [TextII.mem_sqrtCut]
  Hint "その数の平方を調べ、選言が成り立つことを計算します。"
  Hint (hidden := true) "入力例　`norm_num`"
  norm_num
  Hint "もとの元が非正であることから、選んだ数のほうが大きいと示します。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith
  Hint (strict := true) "もう一方の枝では、場合分けの仮定から正値性を引き出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < {q} := lt_of_not_ge {h}`"
  have hp : 0 < q := lt_of_not_ge h
  Hint (strict := true) "所属条件から非正の可能性を取り除きます。"
  Hint (hidden := true) (strict := true) "入力例　`have hs := {hq}.resolve_left {h}`"
  have hs := hq.resolve_left h
  Hint "第57・58問の両方が使える候補を指定します。"
  Hint (hidden := true) "入力例　`refine ⟨TextII.sqrtStep {q}, ?_, ?_⟩`"
  refine ⟨TextII.sqrtStep q, ?_, ?_⟩
  Hint "候補が切断に残るための条件を書き出します。"
  Hint (hidden := true) "入力例　`rw [TextII.mem_sqrtCut]`"
  rw [TextII.mem_sqrtCut]
  Hint "第58問は選言のどちら側を与えますか。"
  Hint (hidden := true) "入力例　`exact Or.inr (TextII.sqrtStepBelow {q} {hp} {hs})`"
  exact Or.inr (TextII.sqrtStepBelow q hp hs)
  Hint "第57問を使って、候補がもとの元より大きいと確かめます。"
  Hint (hidden := true) "入力例　`exact TextII.sqrtStepLarger {q} {hp} {hs}`"
  exact TextII.sqrtStepLarger q hp hs

NewTheorem TextII.sqrtStepBelow

Conclusion "
### 証明を振り返る
非正の元からは、例えば 1 に進めます。正の元からは第57・58問によって、より大きく、しかも切断に残る有理数に進めます。したがって、切断全体に最大元はありません。
"
