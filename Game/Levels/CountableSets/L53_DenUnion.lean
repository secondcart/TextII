import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 53
Title "すべての分母の和集合"

Introduction "
第52問の行を全部合わせます。どの有理数にも少なくとも一つ所属する行があるでしょうか。同じ数が複数の行に載ってもよいことに注意します。
"

/-- すべての分母の和集合。 -/
Statement : (⋃ q : TextII.PosNat, TextII.denominatorRow q) = Set.univ := by
  Hint "任意の有理数について、ある行に載ることと全体集合に属することを比べます。"
  Hint (hidden := true) "入力例　`ext r`"
  ext r
  Hint "まず、ある行に現れる有理数が `Set.univ` に属する向きから示します。"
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
  Hint "どこかの行に属することを、その行の分母の存在に読み替えます。"
  Hint (hidden := true) "入力例　`apply Set.mem_iUnion.mpr`"
  apply Set.mem_iUnion.mpr
  Hint "有理数 {r} の既約分数から、どの行とどの分子を指定できますか。"
  Hint (hidden := true) "入力例　`exact ⟨⟨{r}.den, {r}.den_pos⟩, ⟨{r}.num, Rat.num_div_den {r}⟩⟩`"
  exact ⟨⟨r.den, r.den_pos⟩, ⟨r.num, Rat.num_div_den r⟩⟩

NewTheorem TextII.denominatorRowCountable

Conclusion "
### 紙の証明
どの行の値も有理数です。逆に有理数 r を取ると、その正の分母 `r.den` の行で分子を `r.num` とすれば r が現れます。両方向の所属が成り立つので、和集合は `Set.univ` に等しくなります。
"
