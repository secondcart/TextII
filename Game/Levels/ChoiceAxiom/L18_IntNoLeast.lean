import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 18
Title "整数の通常の順序は整列順序でない"

Introduction "
第13問の自然数を整数に替えると、通常の順序で最小元を選ぶ規則は、整数全体にも使えるでしょうか。
"

/-- 整数の通常の順序は整列順序でない。 -/
Statement : ¬ TextII.HasLeastMembers (fun a b : ℤ => a ≤ b) := by
  Hint "どの非空部分集合にも最小元があると仮定します。"
  Hint (hidden := true) "入力例　`intro hw`"
  intro hw
  Hint (strict := true) "`Set.univ` に仮定を使います。非空性を示すには整数を一つ挙げれば十分です。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hw} (Set.univ : Set ℤ) ⟨0, Set.mem_univ 0⟩ with ⟨m, hm, hmin⟩`"
  rcases hw (Set.univ : Set ℤ) ⟨0, Set.mem_univ 0⟩ with ⟨m, hm, hmin⟩
  Hint (strict := true) "最小元の候補より小さく、しかも整数全体に入る数を探しましょう。その数に最小性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hle : {m} ≤ {m} - 1 := {hmin} ({m} - 1) (Set.mem_univ ({m} - 1))`"
  have hle : m ≤ m - 1 := hmin (m - 1) (Set.mem_univ (m - 1))
  Hint "最小性から得た不等式は、整数の大小関係と両立しますか。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.intNotWellOrdered
DisabledTheorem TextII.intNotWellOrdered

Conclusion "
### 紙の証明
整数全体は 0 を含むので空ではありません。最小の整数を `m` とすると、整数 `m - 1` にも `m ≤ m - 1` が成り立つはずです。これは矛盾です。したがって通常の順序は整列順序ではありません。
"
