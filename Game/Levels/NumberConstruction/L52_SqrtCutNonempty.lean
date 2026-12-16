import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 52
Title "平方根の切断：非空"

Introduction "
平方根を有理数として仮定せず、非正の数と平方が 2 より小さい数を集めます。`TextII.mem_sqrtCut` で所属をこの二つの場合に分けられます。

式を整理して `0 ≤ 0 ∨ 0 ^ 2 < 2` という形で考えてみましょう。
"

/-- 平方根の切断：非空。 -/
Statement : TextII.sqrtCut.Nonempty := by
  Hint (strict := true) "0を元として選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨0, ?_⟩`"
  refine ⟨0, ?_⟩
  Hint (strict := true) "所属条件を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.mem_sqrtCut]`"
  rw [TextII.mem_sqrtCut]
  Hint (strict := true) "第一の条件で十分です。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "目標は `0 ≤ 0` です。0以下です。"
  Hint (hidden := true) (strict := true) "入力例　`exact le_refl 0`"
  exact le_refl 0

NewDefinition TextII.sqrtCut
NewTheorem TextII.closedRayNotCut TextII.mem_sqrtCut

Conclusion "
### 紙の証明
0 は非正なので、平方根の切断を定める二条件のうち第一の条件を満たす。したがって 0 が集合の元である。非空性にはこの一つの例で十分である。
"
