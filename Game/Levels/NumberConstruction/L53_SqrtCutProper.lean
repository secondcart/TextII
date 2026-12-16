import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 53
Title "平方根の切断：真部分集合"

Introduction "
平方根を有理数として仮定せず、非正の数と平方が 2 より小さい数を集めます。`TextII.mem_sqrtCut` で所属をこの二つの場合に分けられます。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。
"

/-- 平方根の切断：真部分集合。 -/
Statement : ∃ x : ℚ, x ∉ TextII.sqrtCut := by
  Hint (strict := true) "2は切断に属しません。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨2, ?_⟩`"
  refine ⟨2, ?_⟩
  Hint (strict := true) "所属条件を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.mem_sqrtCut]`"
  rw [TextII.mem_sqrtCut]
  Hint (strict := true) "どちらも偽です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewTheorem TextII.sqrtCutNonempty

Conclusion "
### 証明を振り返る
2 は正であり、平方が 4 なので 2 未満という条件も満たしません。したがって平方根を表す切断には入らず、切断は有理数全体とは異なります。
"
