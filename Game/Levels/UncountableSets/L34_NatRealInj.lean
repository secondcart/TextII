import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 34
Title "自然数から実数への単射"

Introduction "
自然数を実数として読み直しても、異なる自然数は区別できるでしょうか。第19回第44問で有理数に移したときと同じ方法を試しましょう。

型変換の前後で等号を移す `exact_mod_cast` が使えます。
"

/-- 自然数から実数への単射。 -/
Statement : Function.Injective (fun n : ℕ => (n : ℝ)) := by
  Hint "実数に送った値が等しい二つの自然数を取ります。"
  Hint (hidden := true) "入力例　`intro a b h`"
  intro a b h
  Hint "無名関数を適用した等号を型変換の等号に直します。"
  Hint (hidden := true) "入力例　`change ({a} : ℝ) = ({b} : ℝ) at {h}`"
  change (a : ℝ) = (b : ℝ) at h
  Hint "実数への型変換を取り除きます。"
  Hint (hidden := true) "入力例　`exact_mod_cast {h}`"
  exact_mod_cast h

NewTheorem TextII.intervalNotCountable

Conclusion "
### 証明を振り返る
二つの自然数が実数として一致すれば、型変換の前の自然数も一致します。この単射が、次の濃度の比較で小さい側から大きい側への向きを与えます。
"
