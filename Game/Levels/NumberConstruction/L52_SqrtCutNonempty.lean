import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 52
Title "√2 の切断は空でない"

Introduction "
境界を有理数で書かずに、√2 より小さい側をどう指定できるでしょうか。

`TextII.sqrtCut` は `q ≤ 0 ∨ q ^ 2 < 2` を満たす有理数の集合です。例えば −3 も入れたいので、平方だけで決めずに非正の数をすべて含めます。まず中の元を一つ探します。
"

/-- √2 の切断は空でない。 -/
Statement : TextII.sqrtCut.Nonempty := by
  Hint "平方を計算せず、左の条件だけで所属を示せる数はありますか。"
  Hint (hidden := true) "入力例　`refine ⟨0, ?_⟩`"
  refine ⟨0, ?_⟩
  Hint "`TextII.mem_sqrtCut` を使い、選んだ数の所属を二つの条件に分けます。"
  Hint (hidden := true) "入力例　`rw [TextII.mem_sqrtCut]`"
  rw [TextII.mem_sqrtCut]
  Hint "非正であることを使うので、左側を選びます。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "等号を許す不等式の反射性で終わります。"
  Hint (hidden := true) "入力例　`exact le_refl 0`"
  exact le_refl 0

NewDefinition TextII.sqrtCut
NewTheorem TextII.closedRayNotCut TextII.mem_sqrtCut

Conclusion "
### 紙の証明
0 は 0 以下なので、選言の左側を満たします。したがってこの集合は空ではありません。
"
