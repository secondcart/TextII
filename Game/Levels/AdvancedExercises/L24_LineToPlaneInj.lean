import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 24
Title "実数直線から実数平面への単射"

Introduction "
平面と直線を比べるには、まず直線上の点をどこに並べると、元の位置を読み戻せるでしょうか。

`TextII.lineToPlane` は `x` を `(x, 0)` に送ります。あとで逆向きの単射と組み合わせます。
"

/-- 実数直線から実数平面への単射。 -/
Statement : Function.Injective TextII.lineToPlane := by
  Hint "横軸上で像が一致する二つの実数と、その等式を受け取ります。"
  Hint (hidden := true) "入力例　`intro x y h`"
  intro x y h
  Hint "`{h}` の両辺に第一成分を取り出す関数を適用します。"
  Hint (hidden := true) "入力例　`exact congrArg Prod.fst {h}`"
  exact congrArg Prod.fst h

NewDefinition TextII.lineToPlane
NewTheorem TextII.finiteSubsetsCountable

Conclusion "
### 証明を振り返る
`(x, 0) = (y, 0)` なら、第一成分を読むだけで `x = y` です。これで直線から平面への単射ができました。
"
