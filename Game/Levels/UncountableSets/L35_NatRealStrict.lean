import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 35
Title "自然数の濃度は実数の濃度より真に小さい"

Introduction "
第34問の単射だけで、濃度が真に小さいと結論できるでしょうか。

第18回の `TextII.SizeLT` の二条件のうち、全単射の存在を否定するために第31問をどう使いますか。
"

/-- 自然数の濃度は実数の濃度より真に小さい。 -/
Statement : TextII.SizeLT ℕ ℝ := by
  Hint "`SizeLT` は単射の存在と全単射の不存在の連言です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "第34問の単射を `TextII.sizeLEOfInj` に渡します。自然数から実数への型変換は `Nat.cast` と書けます。"
  Hint (hidden := true) "入力例　`exact TextII.sizeLEOfInj (Nat.cast : ℕ → ℝ) TextII.natRealInj`"
  exact TextII.sizeLEOfInj (Nat.cast : ℕ → ℝ) TextII.natRealInj
  Hint "全単射が存在すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "全単射を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint "逆向きの単射が存在すれば実数は可算になり矛盾します。"
  Hint (hidden := true) "入力例　`exact TextII.realsNotCountable (TextII.countableOfInj {e}.symm {e}.symm.injective)`"
  exact TextII.realsNotCountable (TextII.countableOfInj e.symm e.symm.injective)

NewTheorem TextII.realsNotCountable TextII.natRealInj

Conclusion "
### 証明を振り返る
自然数から実数へは単射があります。仮に全単射もあれば、その逆写像で実数に自然数の番号を振れてしまいます。第31問と矛盾するので、自然数の濃度は実数の濃度より真に小さいと分かります。
"
