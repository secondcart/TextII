import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 35
Title "自然数の濃度は実数の濃度より真に小さい"

Introduction "
二値列全体が非可算だと分かっています。実数や閉区間への単射を用意した今、もし終域が可算ならどうなるかを考えます。

ここで示すのは `TextII.SizeLT ℕ ℝ` です。
"

/-- 自然数の濃度は実数の濃度より真に小さい。 -/
Statement : TextII.SizeLT ℕ ℝ := by
  Hint (strict := true) "SizeLT は単射の存在と全単射の不存在の連言です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "自然数から実数への単射を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.sizeLEOfInj (fun n : ℕ => (n : ℝ)) TextII.natRealInj`"
  exact TextII.sizeLEOfInj (fun n : ℕ => (n : ℝ)) TextII.natRealInj
  Hint (strict := true) "全単射が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "全単射を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "逆向きの単射が存在すれば実数は可算になり矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.realsNotCountable (TextII.countableOfInj {e}.symm {e}.symm.injective)`"
  exact TextII.realsNotCountable (TextII.countableOfInj e.symm e.symm.injective)

NewTheorem TextII.realsNotCountable TextII.natRealInj TextII.natRealStrict

Conclusion "
### 証明を振り返る
自然数から実数には単射があります。仮に全単射もあれば実数は可算になってしまうので、濃度の不等号は厳密です。
"
