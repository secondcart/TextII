import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 18
Title "分母の非零条件"

Introduction "
分母は 0 でないという証明を持たせます。`rw [TextII.ratRel_iff]` で分数の同値性を交差積の等式に直し、非零条件をどこで使うかに注目しましょう。

ここで示すのは `↑p.2 ≠ 0` です。
"

/-- 分母の非零条件。 -/
Statement (p : TextII.RatPair) : p.2.val ≠ 0 := by
  Hint (strict := true) "部分型に含まれる証明を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {p}.2.property`"
  exact p.2.property

NewDefinition TextII.RatPair
NewTheorem TextII.intNegMk

Conclusion "
### 証明を振り返る
分母は整数の値と 0 でないことの証明を持つ部分型です。交差積を消去するとき、分母の非零性を改めて仮定する必要はありません。
"
