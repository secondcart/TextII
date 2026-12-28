import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 35
Title "二つの実数を比較列の組へ送る単射"

Introduction "
平面の二点のうち一方の座標だけが違うとき、比較列の組でその違いは分かるでしょうか。

`TextII.psiPair` は横座標と縦座標に、それぞれ第31問の `TextII.psi` を適用します。
"

/-- 二つの実数を比較列の組へ送る単射。 -/
Statement : Function.Injective TextII.psiPair := by
  Hint "平面の二点と、それらの比較列の組が等しいという仮定を取ります。"
  Hint (hidden := true) "入力例　`intro p q h`"
  intro p q h
  Hint "二点の等号を座標ごとの等号に分けます。"
  Hint (hidden := true) "入力例　`apply Prod.ext`"
  apply Prod.ext
  Hint "第一座標の等号には、比較列の単射性を使います。"
  Hint (hidden := true) "入力例　`apply TextII.psiInj`"
  apply TextII.psiInj
  Hint "`{h}` の両辺から第一の列を取り出しましょう。"
  Hint (hidden := true) "入力例　`exact congrArg Prod.fst {h}`"
  exact congrArg Prod.fst h
  Hint "第二座標も、比較列を比べる問題に直します。"
  Hint (hidden := true) "入力例　`apply TextII.psiInj`"
  apply TextII.psiInj
  Hint "`{h}` の両辺から今度は第二の列を取り出します。"
  Hint (hidden := true) "入力例　`exact congrArg Prod.snd {h}`"
  exact congrArg Prod.snd h

NewDefinition TextII.psiPair
NewTheorem TextII.interleaveInj

Conclusion "
### 証明を振り返る
比較列の組が等しいなら、それぞれの列が等しいので、第31問から対応する座標が一致します。したがって平面の二点も一致します。
"
