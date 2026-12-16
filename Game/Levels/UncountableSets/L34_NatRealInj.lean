import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 34
Title "自然数から実数への単射"

Introduction "
二値列全体が非可算だと分かっています。実数や閉区間への単射を用意した今、もし終域が可算ならどうなるかを考えます。

二つの入力に対して出力が等しいと仮定します。出力のどの情報から元の入力を復元できるでしょうか。
"

/-- 自然数から実数への単射。 -/
Statement : Function.Injective (fun n : ℕ => (n : ℝ)) := by
  Hint (strict := true) "実数に送った値が等しい二つの自然数を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b h`"
  intro a b h
  Hint (strict := true) "無名関数を適用した等号を型変換の等号に直します。"
  Hint (hidden := true) (strict := true) "入力例　`change ({a} : ℝ) = ({b} : ℝ) at {h}`"
  change (a : ℝ) = (b : ℝ) at h
  Hint (strict := true) "実数への型変換を取り除きます。"
  Hint (hidden := true) (strict := true) "入力例　`exact_mod_cast {h}`"
  exact_mod_cast h

Conclusion "
### 証明を振り返る
自然数をそのまま実数として読めば、異なる自然数は異なる実数に移ります。これで自然数から実数への濃度の比較ができます。
"
