import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 9
Title "整数加法は代表元によらない"

Introduction "
第7・8問では一つの数を複数の組で表せました。足し算の前に代表元を替えると、和の表す数も変わるでしょうか。

`TextII.intAddPair` は足す分どうし、引く分どうしを足します。二つの入力の同値性から、出力の同値性を確かめます。
"

/-- 整数加法は代表元によらない。 -/
Statement (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intAddPair p q) (TextII.intAddPair p' q') := by
  Hint "第一項の代表元について、`{hp}` を交差和の等式に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.intRel_iff] at {hp}`"
  rw [TextII.intRel_iff] at hp
  Hint "第二項についても `{hq}` を足し算の等式に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.intRel_iff] at {hq}`"
  rw [TextII.intRel_iff] at hq
  Hint "目標では交差和と、組の各成分を足す規則の両方を展開します。"
  Hint (hidden := true) "入力例　`simp only [TextII.intRel_iff, TextII.intAddPair]`"
  simp only [TextII.intRel_iff, TextII.intAddPair]
  Hint "二つの仮定を辺々足すと、和の組に必要な交差和が現れます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewDefinition TextII.intAddPair
NewTheorem TextII.intExampleTwo

Conclusion "
### 証明を振り返る
二つの交差和の等式を足して項を並べ替えると、和の代表元どうしの交差和が等しくなります。これで類の上に加法を定められます。
"
