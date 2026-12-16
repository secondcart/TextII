import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 53
Title "すべての分母の和集合"

Introduction "
正の分母を一つ固定すると、分子は整数を順に並べれば尽くせます。分母の番号と分子の番号を合わせれば有理数全体を扱えます。

集合の等号を所属条件の同値に帰着します。
"

/-- すべての分母の和集合。 -/
Statement : (⋃ q : TextII.PosNat, TextII.denominatorRow q) = Set.univ := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint "任意の有理数を取ります。"
  Hint (hidden := true) "入力例　`intro r`"
  intro r
  Hint "同値を二方向に分けます。最初は `{r} ∈ ⋃ q, TextII.denominatorRow q → {r} ∈ univ` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "和集合に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro hr`"
  intro hr
  Hint "すべての有理数は全体集合に属します。"
  Hint (hidden := true) "入力例　`exact Set.mem_univ {r}`"
  exact Set.mem_univ r
  Hint "全体集合の元を取ります。"
  Hint (hidden := true) "入力例　`intro hr`"
  intro hr
  Hint "所属する分母を一つ選びます。"
  Hint (hidden := true) "入力例　`apply Set.mem_iUnion.mpr`"
  apply Set.mem_iUnion.mpr
  Hint "正の分母と分子を証人に選びます。"
  Hint (hidden := true) "入力例　`exact ⟨⟨{r}.den, {r}.den_pos⟩, ⟨{r}.num, Rat.num_div_den {r}⟩⟩`"
  exact ⟨⟨r.den, r.den_pos⟩, ⟨r.num, Rat.num_div_den r⟩⟩

NewTheorem TextII.denominatorRowCountable

Conclusion "
### 紙の証明
任意の有理数には正の分母と整数の分子がある。したがって自分の分母を添字とする行に属する。逆にどの行の元も有理数なので、すべての行の和集合は有理数全体に一致する。
"
