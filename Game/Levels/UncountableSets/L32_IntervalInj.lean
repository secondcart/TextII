import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 32
Title "閉区間への写像も単射"

Introduction "
二値列全体が非可算だと分かっています。実数や閉区間への単射を用意した今、もし終域が可算ならどうなるかを考えます。

途中で `TextII.ternary a = TextII.ternary b` が分かると、どの条件に使えるでしょうか。
"

/-- 閉区間への写像も単射。 -/
Statement : Function.Injective TextII.ternaryInterval := by
  Hint (strict := true) "閉区間の元として出力が一致する二つの列を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b h`"
  intro a b h
  Hint (strict := true) "閉区間から実数への値の写像を等号の両辺に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : TextII.ternary {a} = TextII.ternary {b} := congrArg (fun x : ↥(Set.Icc (0 : ℝ) 1) => x.val) {h}`"
  have heq : TextII.ternary a = TextII.ternary b := congrArg (fun x : ↥(Set.Icc (0 : ℝ) 1) => x.val) h
  Hint (strict := true) "三進級数の単射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.ternaryInj {heq}`"
  exact TextII.ternaryInj heq

NewDefinition TextII.ternaryInterval

Conclusion "
### 証明を振り返る
出力を閉区間の元として扱っても、その実数値は変わりません。区間内の等式を実数の等式に戻せば、元の単射性が使えます。
"
