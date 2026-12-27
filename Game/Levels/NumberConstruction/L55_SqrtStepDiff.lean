import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 55
Title "更新式と元の値の差"

Introduction "
第48問では境界との中点を使えました。境界が分からない今回は、正の有理数 q を `TextII.sqrtStep q = (2 * q + 2) / (q + 2)` に動かします。値が増えるかどうかをどの差で判定できますか。

`field_simp [hd]` は、分母が 0 でないという証明 `hd` を使って分母を払います。
"

/-- 更新式と元の値の差。 -/
Statement (q : ℚ) (h : 0 < q) : TextII.sqrtStep q - q = (2 - q ^ 2) / (q + 2) := by
  Hint (strict := true) "q が正であることから、分母 q + 2 が 0 でないと示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hd : {q} + 2 ≠ 0 := by linarith`"
  have hd : q + 2 ≠ 0 := by linarith
  Hint "`TextII.sqrtStep` を分数の形に戻します。"
  Hint (hidden := true) "入力例　`unfold TextII.sqrtStep`"
  unfold TextII.sqrtStep
  Hint "分母を払った後、残った等式を `ring` で整理します。`<;>` は前の操作で生じた各目標に次の操作を適用します。"
  Hint (hidden := true) "入力例　`field_simp [{hd}] <;> ring`"
  field_simp [hd] <;> ring

NewTactic «field_simp»
NewDefinition TextII.sqrtStep
NewTheorem TextII.sqrtCutDownward

Conclusion "
### 証明を振り返る
更新後からもとの値を引くと (2 − q²)/(q + 2) です。分母が正なので、増減を知るには q² と 2 の大小を比べれば十分です。
"
