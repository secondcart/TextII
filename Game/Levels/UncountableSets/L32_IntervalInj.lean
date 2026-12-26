import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 32
Title "閉区間への写像も単射"

Introduction "
第18問の評価を使い、三進級数の終域を閉区間 `[0, 1]` に絞ります。元の単射性をそのまま使えるでしょうか。

`TextII.ternaryInterval s` は、実数値に区間内にあることの証明を添えた部分型の元です。
"

/-- 閉区間への写像も単射。 -/
Statement : Function.Injective TextII.ternaryInterval := by
  Hint "閉区間の元として出力が一致する二つの列を取ります。"
  Hint (hidden := true) "入力例　`intro a b h`"
  intro a b h
  Hint (strict := true) "閉区間の元から値を取り出す `Subtype.val` を、等号の両辺に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : TextII.ternary {a} = TextII.ternary {b} := congrArg Subtype.val {h}`"
  have heq : TextII.ternary a = TextII.ternary b := congrArg Subtype.val h
  Hint "三進級数の単射性を利用します。"
  Hint (hidden := true) "入力例　`exact TextII.ternaryInj {heq}`"
  exact TextII.ternaryInj heq

NewDefinition TextII.ternaryInterval

Conclusion "
### 証明を振り返る
閉区間の元として等しければ、`Subtype.val` で取り出した実数値も等しくなります。第30問の単射性を適用すれば、入力の二列は等しくなります。
"
