import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 36
Title "実数平面から実数直線への単射"

Introduction "
二本の比較列を一本にまとめ、さらに一つの実数にしても、平面の二点を区別できるでしょうか。

`TextII.planeToLine` は第35問の比較列の組に第34問の交互配置を施し、最後に第20回第30問で単射性 `TextII.ternaryInj` を示した三進級数で実数を作ります。
"

/-- 実数平面から実数直線への単射。 -/
Statement : Function.Injective TextII.planeToLine := by
  Hint "二点を送った先の実数が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro p q h`"
  intro p q h
  Hint "二点の一致を示すには、まず何の組が一致すれば十分でしょうか。"
  Hint (hidden := true) "入力例　`apply TextII.psiPairInj`"
  apply TextII.psiPairInj
  Hint "第34問の単射性を使い、一本にまとめた列を比べます。"
  Hint (hidden := true) "入力例　`apply TextII.interleaveInj`"
  apply TextII.interleaveInj
  Hint "`TextII.ternaryInj` で、三進級数の値の等号を示す問題に移りましょう。"
  Hint (hidden := true) "入力例　`apply TextII.ternaryInj`"
  apply TextII.ternaryInj
  Hint "三段階をたどった値の等号は、最初の仮定 `{h}` です。"
  Hint (hidden := true) "入力例　`exact {h}`"
  exact h

NewDefinition TextII.planeToLine
NewTheorem TextII.psiPairInj

Conclusion "
### 証明を振り返る
三進級数の単射性で一本の列が決まり、交互配置の単射性で二本の列が決まり、比較列の単射性で二つの座標が決まります。こうして平面から直線への単射ができました。
"
