import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 10
Title "商型上の加法の計算"

Introduction "
第9問で和の類が一つに決まりました。(3, 1) と (4, 1) をそのまま使って足すと、どんな組が得られますか。

`Quotient.liftOn₂` は、二つの代表元での計算と取り替えに関する証明を受け取り、二つの類に対する演算を作ります。
"

/-- 商型上の加法の計算。 -/
Statement : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (7, 2) := by
  Hint "与えられた代表元のまま計算すると右辺の組になります。定義どおりの等しさを使いましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.intAdd Quotient.liftOn₂
NewTheorem TextII.intAddRespect

Conclusion "
### 証明を振り返る
足す分は 3 + 4、引く分は 1 + 1 です。`TextII.intAdd` は和を (7, 2) の類として返します。結果を特定の代表元にそろえる操作は含みません。
"
