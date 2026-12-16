import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 60
Title "平方根2に対応するDedekind切断"

Introduction "
平方と 2 の大小によって、有理数の候補を少しだけ動かします。移動の向きと、移動後も境界の同じ側にとどまることを別々に確認しましょう。

ここで示すのは `TextII.IsCut TextII.sqrtCut` です。
"

/-- 平方根2に対応するDedekind切断。 -/
Statement : TextII.IsCut TextII.sqrtCut := by
  Hint (strict := true) "切断の四条件に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨?_, ?_, ?_, ?_⟩`"
  refine ⟨?_, ?_, ?_, ?_⟩
  Hint (strict := true) "目標は `TextII.sqrtCut.Nonempty` です。空でないことを示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sqrtCutNonempty`"
  exact TextII.sqrtCutNonempty
  Hint (strict := true) "全体ではないことを示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sqrtCutProper`"
  exact TextII.sqrtCutProper
  Hint (strict := true) "下方に閉じていることを使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sqrtCutDownward`"
  exact TextII.sqrtCutDownward
  Hint (strict := true) "どの元にもそれより大きい元があり、最大元を持ちません。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sqrtCutLarger`"
  exact TextII.sqrtCutLarger

NewTheorem TextII.sqrtCutLarger

Conclusion "
### 紙の証明
0 はこの集合に入り、2 は入らない。非正の数はすべて入り、正の範囲では平方の大小から下方閉性が従う。さらに先ほどの更新式で任意の元より大きい元を集合内に取れるから切断である。
"
