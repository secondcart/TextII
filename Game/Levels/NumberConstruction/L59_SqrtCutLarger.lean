import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 59
Title "平方根の切断には最大元がない"

Introduction "
平方と 2 の大小によって、有理数の候補を少しだけ動かします。移動の向きと、移動後も境界の同じ側にとどまることを別々に確認しましょう。

式を整理して `1 ≤ 0 ∨ 1 ^ 2 < 2` という形で考えてみましょう。
"

/-- 平方根の切断には最大元がない。 -/
Statement : ∀ q ∈ TextII.sqrtCut, ∃ r ∈ TextII.sqrtCut, q < r := by
  Hint (strict := true) "任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro q hq`"
  intro q hq
  Hint (strict := true) "所属条件を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.mem_sqrtCut] at {hq}`"
  rw [TextII.mem_sqrtCut] at hq
  Hint (strict := true) "非正か正かで場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases h : {q} ≤ 0`"
  by_cases h : q ≤ 0
  Hint (strict := true) "非正なら1を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨1, ?_, ?_⟩`"
  refine ⟨1, ?_, ?_⟩
  Hint (strict := true) "1の平方は2未満です。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.mem_sqrtCut]`"
  rw [TextII.mem_sqrtCut]
  Hint (strict := true) "具体的な数が入った式を計算して、両辺を比べます。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num
  Hint (strict := true) "1は {q} より大きいです。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith
  Hint (strict := true) "正の場合は更新式を選びます。途中で使う `0 < {q}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < {q} := lt_of_not_ge {h}`"
  have hp : 0 < q := lt_of_not_ge h
  Hint (strict := true) "平方の条件を取り出します。途中で使う `{q} ^ 2 < 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hs := {hq}.resolve_left {h}`"
  have hs := hq.resolve_left h
  Hint (strict := true) "更新式を証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨TextII.sqrtStep {q}, ?_, ?_⟩`"
  refine ⟨TextII.sqrtStep q, ?_, ?_⟩
  Hint (strict := true) "所属条件を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.mem_sqrtCut]`"
  rw [TextII.mem_sqrtCut]
  Hint (strict := true) "平方の評価を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inr (TextII.sqrtStepBelow {q} {hp} {hs})`"
  exact Or.inr (TextII.sqrtStepBelow q hp hs)
  Hint (strict := true) "目標は `{q} < TextII.sqrtStep {q}` です。更新式は元より大きいです。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sqrtStepLarger {q} {hp} {hs}`"
  exact TextII.sqrtStepLarger q hp hs

NewTheorem TextII.sqrtStepBelow

Conclusion "
### 証明を振り返る
非正の元には 1 を、正の元には更新式の値を選べます。どちらも切断内で元より大きいので、この切断に最大元はありません。
"
