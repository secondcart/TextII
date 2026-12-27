import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 19
Title "有理数の関係：反射性"

Introduction "
第1問では差を交差和で比較しました。分数 a/b と c/d を割り算なしで比べるなら、どの二つの積を比べますか。

`TextII.ratRel` は交差積の一致を表します。まず同じ分数を両側に置きます。
"

/-- 有理数の関係：反射性。 -/
Statement (p : TextII.RatPair) : TextII.ratRel p p := by
  Hint "`TextII.ratRel_iff` で同じ組の分子と分母の積を表示しましょう。"
  Hint (hidden := true) "入力例　`rw [TextII.ratRel_iff]`"
  rw [TextII.ratRel_iff]
  Hint "分子と分母を掛ける順序を交換すると左右が一致します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewDefinition TextII.ratRel
NewTheorem TextII.fracDen TextII.ratRel_iff

Conclusion "
### 証明を振り返る
同じ分数の交差積は ab と ba です。整数の乗法の交換法則から反射性が従います。ここではまだ分母を消していません。
"
